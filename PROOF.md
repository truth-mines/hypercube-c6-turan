# Mathematical proof overview

This document explains the proof formalized in `HypercubeC6Turan/` and links each step to its Lean module and theorem.

## Problem statement

Let $Q_n$ denote the $n$-dimensional hypercube graph on vertex set `QVert n := Fin n → Bool` (`hypercubeGraph n`), where two vertices are adjacent when they differ in exactly one coordinate (`flipCoord`). A subgraph $G \le Q_n$ is $C_6$-free (`IsC6Free G`) when $G \le Q_n$ and $G$ contains no injective map $f : \mathrm{Fin}\,6 \hookrightarrow \mathrm{QVert}\,n$ with $G.\mathrm{Adj}\,(f(k))\,(f(k+1))$ for all $k \in \mathrm{Fin}\,6$ (`HasC6 G`).

The edge density of $G$ is

$$\operatorname{edgeDensity}(G) = \frac{|E(G)|}{n \cdot 2^{n-1}}.$$

We prove that for every $n \ge 4$ and every $C_6$-free subgraph $G \le Q_n$,

$$\operatorname{edgeDensity}(G) \le \frac{36{,}037{,}459}{100{,}663{,}296} + \frac{236{,}320{,}301}{2^{20}(n - 1)} + \frac{1{,}394{,}529}{2^{20}(n - 2)} + \frac{393{,}955}{2^{20}(n - 3)}.$$

`Challenge.lean` states this inequality as the single Comparator-checked master theorem `HypercubeC6Turan.hypercube_c6_edge_density_exact`. Because $\frac{36{,}037{,}459}{100{,}663{,}296} < \frac{179}{500} = 0.358$, it immediately implies the single-tail bound $\frac{179}{500} + \frac{228}{n - 3}$, explicit finite-$n$ threshold bounds, and the asymptotic density bound $\pi_e(C_6) \le \frac{36{,}037{,}459}{100{,}663{,}296} < \frac{179}{500}$, all proved as corollaries in `HypercubeC6Turan/Main.lean`.

The proof has five stages: an exact dirty-$Q_2$ zero-density bound, a bundled pure-kernel Kronecker SDP verifier, an integer flag-algebra certificate on $Q_4$, $\operatorname{Aut}(Q_4)$-invariant soundness with dirty-face slack, and oriented $Q_4$ averaging over $Q_n$.

## Step 1. Oriented subcubes and the dirty-$Q_2$ zero-density lemma

Modules: `HypercubeC6Turan/ChallengeDefs.lean`, `HypercubeC6Turan/Defs.lean`, and `HypercubeC6Turan/ZeroDensity.lean`.

An oriented $k$-subcube of $Q_n$ (`OrientedSubcube k n`) consists of an injection $\mathrm{dirs} : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$ and a base vertex $\mathrm{base} \in \{0, 1\}^n$ that is `false` on every active coordinate $\mathrm{dirs}(i)$. Its exact cardinality is

$$\left|\mathrm{OrientedSubcube}(k, n)\right| = n^{\underline{k}} \cdot 2^{n - k}$$

(`card_orientedSubcube`). Pulling $G$ back along an oriented $k$-subcube preserves the $C_6$-free property (`OrientedSubcube.pullback_isC6Free`), and `edgeCount G` equals the number of oriented $1$-subcubes whose unique edge lies in $G$ (`edgeCount_eq_card_oriented1`).

Call an oriented $Q_2$ subcube $E$ dirty when it contains at least three edges of $G$ (`3 ≤ q2EdgeCount G E`), and denote the set of dirty oriented $Q_2$ subcubes by `dirtyOrientedQ2 G`. Every dirty oriented $Q_2$ has at least one of its four edge slots $s \in \mathrm{Fin}\,4$ whose opposite three edges form a length-3 path in $G$ between the endpoints of slot $s$ (`exists_oppositePath3_of_ge_three`).

If two distinct oriented $Q_2$ subcubes mapped to the same oriented $1$-subcube $e$ with the same axis orientation (`slotToOriented1`) and both contained the opposite length-3 path, then their perpendicular directions would differ. The union of the two length-3 paths would then form a 6-cycle in the $Q_3$ spanned by the edge direction and the two perpendicular directions, contradicting `IsC6Free G` (`slotToOriented1_inj_of_isC6Free`). Counting elements of `OrientedSubcube 1 n × Bool` gives the exact pigeonhole bound

$$\left|\mathrm{dirtyOrientedQ2}(G)\right| \le n \cdot 2^n$$

(`card_dirtyOrientedQ2_le`), and dividing by $n(n-1) 2^{n-2}$ yields the density bound

$$\frac{\left|\mathrm{dirtyOrientedQ2}(G)\right|}{\left|\mathrm{OrientedSubcube}(2, n)\right|} \le \frac{4}{n - 1}$$

for every $n \ge 2$ (`dirtyOrientedQ2_density_le`).

## Step 2. Pure-kernel Kronecker SDP verification

Modules: `HypercubeC6Turan/KroneckerSDP/Core.lean` and `HypercubeC6Turan/KroneckerSDP/Sound.lean`.

To verify thousands of integer Gram inner products inside the Lean kernel without `native_decide`, we pack each signed length-$d$ integer row $x \in \mathbb{Z}^d$ into a biased nonnegative row $a_k = x_k + B \in [0, C)$ and form two radix-$R$ polynomials with $R > d C^2$:

$$P(a) = \sum_{k=0}^{d-1} a_k R^k, \qquad Q(a) = \sum_{k=0}^{d-1} a_k R^{d - 1 - k}, \qquad S(a) = \sum_{k=0}^{d-1} a_k.$$

Because the convolution coefficient at degree $d - 1$ satisfies $\sum_{k=0}^{d-1} a_k b_k < d C^2 < R$, no carry enters or leaves slot $d - 1$ in the integer product $P(a) Q(b)$. Extracting slot $d - 1$ (`kdotBiased`) recovers the biased dot product with a single GMP `Nat.mul`, one `Nat.div`, and one `Nat.mod` (`kronecker_dot_eq`). Subtracting the bias cross-terms yields the exact signed inner product:

$$\sum_{k=0}^{d-1} x_k y_k = \left(\sum_{k=0}^{d-1} a_k b_k + d B^2\right) - B\bigl(S(a) + S(b)\bigr)$$

(`signed_dot_from_biased`, `kdotSignedParts_eq`, and `kdotSigned_eq`). For any integer factor matrix $F$, the Gram quadratic form $\sum_{i, j} w_i w_j \langle F_i, F_j \rangle = \sum_k \bigl(\sum_i w_i F_{i,k}\bigr)^2 \ge 0$ (`gram_quadForm_nonneg`). The polymorphic range checkers `checkUpperRange` and `checkListRange` lift boolean `decide +kernel` checks into universally quantified lemmas (`checkUpperRange_sound`, `checkListRange_sound`).

## Step 3. Integer flag-algebra certificate on $Q_4$

Modules: `HypercubeC6Turan/Core.lean`, `HypercubeC6Turan/CertData.lean`, `HypercubeC6Turan/CertU2Check.lean`, `HypercubeC6Turan/CertTablesCheck.lean`, `HypercubeC6Turan/CertMath.lean`, and the 24 files `HypercubeC6Turan/Shard*.lean`.

Fix scale parameters $S = 1024$, $S^2 = 1{,}048{,}576 = 2^{20}$, denominator $D = 96 S^2 = 100{,}663{,}296$, and integer target $T = 36{,}037{,}459 < \frac{179}{500} D$. For a subgraph $H \le Q_4$ encoded as a 32-bit edge mask `q4Mask H`, define the integer test function `psiQ4 (q4Mask H)`:

$$\psi(H) = 3 S^2 |E(H)| + \sum_{f \in \mathrm{Fin}\,8} \mathrm{q1ScoreQ3}(H_f) + 4 \cdot \mathrm{q4Q2Score}(H).$$

The two flag-algebra Gram terms are constructed from exact integer factor matrices:

1. **$Q_1$-rooted block (`M1 = F1 F1ᵀ`)**. A rooted $Q_1$ edge has two types (empty or present), with 7 clean $Q_1 \to Q_2$ extensions of factor rank at most 3 for the empty type and 4 clean extensions of factor rank at most 2 for the edge type. Every diagonal entry satisfies $M_1(a, a) \le D_1 = 1{,}394{,}529$ (`M1_diag_le_D1`). Each of the eight $Q_3$ facets $H_f$ contributes the sum of $M_1$ over its twelve rooted $Q_1$ pairs (`q1ScoreQ3`).
2. **$Q_2$-rooted block (`M2 = F2 F2ᵀ`)**. A clean rooted $Q_2$ face has at most two edges and falls into one of four isomorphism types (empty, single edge, parallel pair, adjacent pair), with 122, 80, 51, and 56 clean $Q_2 \to Q_3$ extensions and factor ranks 2, 7, 0, and 6 packed into $d = 7$ columns (`c6Spec`, with $B = 544$, $C = 1088$, $R = 2^{23}$). Each of the 24 $Q_2$ faces of $Q_4$ shares two orthogonal $Q_3$ facets and contributes $M_2(a, b)$ to `q4Q2Score`.

Using `KroneckerSDP.checkUpperRange`, `CertU2Check.lean` proves inside the Lean kernel that all 12,339 upper-triangular $(i \le j)$ pairs across Types 0, 1, and 3 (258 diagonal and 12,081 off-diagonal entries) satisfy both the diagonal bound $M_2(a, a) \le D_2 = 393{,}955$ (`M2_diag_le_D2`) and the additive upper bound $M_2(a, b) \le u_2(a) + u_2(b)$ (`M2_le_u2_add`). Type 2 has zero factor rows and nonnegative `u2` entries (`cert_u2Nonneg_parallelPair`).

The additive bound $M_2(a, b) \le u_2(a) + u_2(b)$ decouples the 24 shared-face interactions into per-facet upper bounds $\mathrm{q3Ub}(m)$ for all 768 clean $C_6$-free $Q_3$ masks $m$. Modulo the 48-element group $\operatorname{Aut}(Q_3)$, these 768 masks collapse to 35 canonical root orbits. Whenever a clean $C_6$-free $Q_4$ graph has a facet $f$ of maximum `q3Ub` value, moving $f$ to the bottom facet `lo` yields a canonical lower facet `lo` such that every other facet has upper bound at most $\mathrm{q3Ub}(\mathrm{lo})$. Out of the 35 canonical `lo` orbits, 23 are eliminated immediately by `q3Ub`, leaving 12 surviving root orbits. The 24 parallel `Shard*.lean` modules verify by `decide +kernel` that every clean $C_6$-free $Q_4$ extension above those 12 root orbits satisfies $\psi(H) \le T = 36{,}037{,}459$.

## Step 4. Symmetry, clean-$Q_4$ soundness, and dirty-face slack

Modules: `HypercubeC6Turan/Geometry.lean` and `HypercubeC6Turan/Sound.lean`.

`Geometry.lean` proves that the bitmask definitions match `SimpleGraph (QVert k)` adjacency and establishes full $\operatorname{Aut}(Q_4)$-invariance ($|\operatorname{Aut}(Q_4)| = 2^4 \cdot 4! = 384$) of `psiQ4`, `q4Q1Score`, `q4Q2Score`, and the dirty-$Q_2$ count `dirtyQ2Count4`. Stabilizer column permutations and sign flips verified in `CertTablesCheck.lean` guarantee that $M_1$ and $M_2$ do not depend on the choice of orientation within an isomorphism type.

In `Sound.lean`, given any clean $C_6$-free subgraph $K \le Q_4$, we choose a facet of maximum `q3Ub`, apply an automorphism in $\operatorname{Aut}(Q_4)$ (`moveFacetToLo` and `AutQ3.toAutQ4`) to map that facet to the canonical bottom representative, and invoke the matching shard theorem to conclude $\psi(K) \le 36{,}037{,}459$ (`clean_c6free_q4_psi_le`).

For a general $C_6$-free subgraph $K \le Q_4$ that may contain dirty $Q_2$ faces (`dirtyQ2Count4 K ≥ 1`), every single term of $\psi(K)$ is bounded directly from the per-edge, $Q_1$, and $Q_2$ entry maxima. Adding slack $G_{\mathrm{dirty}} = 236{,}320{,}301$ per dirty $Q_2$ face covers the worst-case gap, proving

$$\psi(K) \le 36{,}037{,}459 + 236{,}320{,}301 \cdot \mathrm{dirtyQ2Count4}(K)$$

for every $C_6$-free subgraph $K \le Q_4$ (`any_c6free_q4_psi_le`).

## Step 5. Averaging over oriented $Q_4$ subcubes of $Q_n$

Modules: `HypercubeC6Turan/Averaging.lean` and `HypercubeC6Turan/Main.lean`.

Fix $n \ge 4$ and a $C_6$-free subgraph $G \le Q_n$. Summing `any_c6free_q4_psi_le` over all oriented $4$-subcubes $E \in \mathrm{OrientedSubcube}(4, n)$ yields an integer inequality whose four components double-count cleanly via explicit bijections (`compSubcube1Equiv` and `compFace2Equiv`):

1. **Edge count term** (`sum_oriented4_edgeCount`). Each edge of $G$ appears in $4 (n - 1)^{\underline{3}}$ oriented $4$-subcubes, and each edge of $Q_4$ lies in 3 of the 8 facets, contributing $12 S^2 (n - 1)^{\underline{3}} \cdot \mathrm{edgeCount}(G)$.
2. **$Q_1$-rooted Gram sum** (`sum_oriented4_q4Q1Score_ge`). Grouping by the shared oriented $1$-subcube $E_1$ yields a sum of off-diagonal pairs $\sum_{a \ne b} M_1(E_1, a, b)$. Adding and subtracting the diagonal terms and applying `KroneckerSDP.gram_quadForm_nonneg` bounds this sum from below by minus the diagonal correction with factor $D_1 = 1{,}394{,}529$, which scales as $\frac{D_1}{S^2 (n - 2)}$ after normalization.
3. **$Q_2$-rooted Gram sum** (`sum_oriented4_q4Q2Score_ge`). Grouping by the shared oriented $2$-subcube $E_2$ and applying `KroneckerSDP.gram_quadForm_nonneg` bounds the sum from below by minus the diagonal correction with factor $D_2 = 393{,}955$, which scales as $\frac{D_2}{S^2 (n - 3)}$ after normalization.
4. **Dirty-$Q_2$ term** (`sum_oriented4_dirtyQ2Count`). Each dirty oriented $2$-subcube lies in $6 (n - 2)^{\underline{2}}$ oriented $4$-subcubes. Substituting `dirtyOrientedQ2_density_le` bounds this term by $\frac{G_{\mathrm{dirty}}}{S^2 (n - 1)}$ after normalization.

Dividing by $96 S^2 \cdot n(n-1)(n-2)(n-3) 2^{n-4} = D \cdot \left|\mathrm{OrientedSubcube}(4, n)\right|$ proves the Comparator-checked master theorem `hypercube_c6_edge_density_exact` in `HypercubeC6Turan/Averaging.lean`:

$$\operatorname{edgeDensity}(G) \le \frac{36{,}037{,}459}{100{,}663{,}296} + \frac{236{,}320{,}301}{1{,}048{,}576 (n - 1)} + \frac{1{,}394{,}529}{1{,}048{,}576 (n - 2)} + \frac{393{,}955}{1{,}048{,}576 (n - 3)}.$$

Finally, `HypercubeC6Turan/Main.lean` derives eight immediate corollaries from `hypercube_c6_edge_density_exact`. Bounding $(n - 1)^{-1}$ and $(n - 2)^{-1}$ above by $(n - 3)^{-1}$ and checking $\frac{236{,}320{,}301 + 1{,}394{,}529 + 393{,}955}{1{,}048{,}576} \le 228$ yields `hypercube_c6_edge_density_le_exact_const`, `hypercube_c6_edge_density_le`, the finite-$n$ threshold bounds `hypercube_c6_edge_density_lt_baber` ($n \ge 29{,}347$), `hypercube_c6_edge_density_lt_prior_lean` ($n \ge 33{,}047$), and `hypercube_c6_edge_density_lt_strict` ($n \ge 24{,}000{,}000{,}000$), and the asymptotic bounds `hypercube_c6_eventually_lt`, `hypercube_c6_asymptotic_exact_bound`, and `hypercube_c6_asymptotic_bound`.
