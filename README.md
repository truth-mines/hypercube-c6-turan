# Upper bound on the hypercube `C₆` edge Turán density

This standalone Lean 4.35.0 repository proves an explicit finite-`n` upper bound on the edge density of `C₆`-free subgraphs of the `n`-dimensional hypercube `Qₙ`:

$$\operatorname{edgeDensity}(G) \le \frac{36{,}037{,}459}{100{,}663{,}296} + \frac{236{,}320{,}301}{2^{20}(n - 1)} + \frac{1{,}394{,}529}{2^{20}(n - 2)} + \frac{393{,}955}{2^{20}(n - 3)} \le \frac{179}{500} + \frac{228}{n - 3}$$

for every integer `n ≥ 4` and every `C₆`-free subgraph `G ≤ Qₙ`, where `edgeDensity G = |E(G)| / (n · 2^{n - 1})`. Because `36037459 / 100663296 ≈ 0.3579999904 < 179 / 500 = 0.358`, the asymptotic `C₆` edge Turán density satisfies `π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`.

## Master theorem and corollaries

`Challenge.lean` defines the seven core hypercube declarations (`QVert`, `flipCoord`, `hypercubeGraph`, `HasC6`, `IsC6Free`, `edgeCount`, and `edgeDensity`) and states the single master theorem that Palomar Comparator checks against `Solution.lean`.

- `HypercubeC6Turan.hypercube_c6_edge_density_exact` (proved in `HypercubeC6Turan/Averaging.lean`) establishes the exact three-term finite-`n` bound for every `n ≥ 4` and every `C₆`-free subgraph `G ≤ Qₙ`. Because its leading constant satisfies `36037459 / 100663296 < 179 / 500 = 0.358`, it immediately yields `π_e(C₆) ≤ 36037459 / 100663296 < 179 / 500`.

`HypercubeC6Turan/Main.lean` derives eight immediate finite-`n` and asymptotic corollaries from `hypercube_c6_edge_density_exact` inside `Solution`:

1. `HypercubeC6Turan.hypercube_c6_edge_density_le_exact_const` combines the three lower-order terms into `edgeDensity G ≤ 36037459 / 100663296 + 228 / (n - 3)` for every `n ≥ 4`.
2. `HypercubeC6Turan.hypercube_c6_edge_density_le` relaxes the leading constant to `edgeDensity G ≤ 179 / 500 + 228 / (n - 3)` for every `n ≥ 4`.
3. `HypercubeC6Turan.hypercube_c6_edge_density_lt_baber` proves `edgeDensity G < 36577 / 100000` for every `n ≥ 29347`. This bound strictly improves Baber (2012, `arXiv:1201.3587`, Theorem 4.1).
4. `HypercubeC6Turan.hypercube_c6_edge_density_lt_prior_lean` proves `edgeDensity G < 3649 / 10000` for every `n ≥ 33047`. This bound strictly improves the prior Lean 4 bound of `0.3649`.
5. `HypercubeC6Turan.hypercube_c6_edge_density_lt_strict` proves `edgeDensity G < 179 / 500` for every `n ≥ 24000000000`.
6. `HypercubeC6Turan.hypercube_c6_eventually_lt` states that there exists `N` such that every `C₆`-free subgraph of `Qₙ` with `n ≥ N` satisfies `edgeDensity G < 179 / 500`.
7. `HypercubeC6Turan.hypercube_c6_asymptotic_exact_bound` states that for every `ε > 0`, there exists `N` such that every `C₆`-free subgraph of `Qₙ` with `n ≥ N` satisfies `edgeDensity G < 36037459 / 100663296 + ε`.
8. `HypercubeC6Turan.hypercube_c6_asymptotic_bound` states that for every `ε > 0`, there exists `N` such that every `C₆`-free subgraph of `Qₙ` with `n ≥ N` satisfies `edgeDensity G < 179 / 500 + ε`.

The 40 solution and library `.lean` files contain 9,369 lines and 363 proved statements (136 theorems and 227 lemmas). The Comparator-checked master theorem and every corollary in `HypercubeC6Turan/Main.lean` depend strictly on the three standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`), with zero `sorry` outside `Challenge.lean` and zero `native_decide`. Regenerate these counts from the repository root with:

```bash
python3 -c '
import re
from pathlib import Path
files = [p for p in sorted(Path(".").rglob("*.lean")) if ".lake" not in p.parts and p.name != "Challenge.lean"]
lines = sum(len(p.read_text().splitlines()) for p in files)
thms = sum(len(re.findall(r"^\s*(?:private\s+|protected\s+)?theorem\s+", p.read_text(), re.M)) for p in files)
lems = sum(len(re.findall(r"^\s*(?:private\s+|protected\s+)?lemma\s+", p.read_text(), re.M)) for p in files)
print(f"{len(files)} files, {lines} lines, {thms} theorems, {lems} lemmas, {thms + lems} proved statements")
'
```

## Background and comparison with prior bounds

Paul Erdős asked whether `ex(Qₙ, C₆) = o(e(Qₙ))` (Erdős Problem #666). Chung (1992) and Brouwer, Dejter, and Thomassen (1993) answered this question negatively by proving `π_e(C₆) ≥ 1 / 4`. Conder (1993) constructed a 3-coloring of the edges of `Qₙ` with no monochromatic `C₆`, which yields `C₆`-free subgraphs of edge density at least `1 / 3` for every `n ≥ 3`.

The table below compares known asymptotic upper bounds on `π_e(C₆)` against Conder's `1 / 3` lower bound.

| Source | Method | Upper bound | Gap above `1 / 3` |
| --- | --- | ---: | ---: |
| Chung (1992) | Double counting | `√2 - 1 ≈ 0.4142135624` | `0.0808802290` |
| Balogh, Hu, Lidický, and Liu (2014) | Flag algebras on `Q₃` | `0.3755000000` | `0.0421666667` |
| Baber (2012, `arXiv:1201.3587`) | Flag algebras on `Q₄` | `0.3657700000` | `0.0324366667` |
| `nil-commits/hypercube-c6-turan-lean4` (Nov 2026) | Lean 4 flag algebras | `0.3649000000` | `0.0315666667` |
| This formalization (clean rational bound) | Lean 4 `Q₄` Kronecker SDP | `179 / 500 = 0.3580000000` | `0.0246666667` |
| This formalization (certified constant) | Lean 4 `Q₄` Kronecker SDP | `36037459 / 100663296 ≈ 0.3579999904` | `0.0246666571` |
| Conder (1993, lower bound) | Explicit 3-coloring | `1 / 3 ≈ 0.3333333333` | `0.0000000000` |

Pejić (`arXiv:2608.12237`, 2026) cites Baber's `0.36577` as the standing preprint upper bound. The exact certified constant `36037459 / 100663296` reduces the gap above `1 / 3` by `23.95%` relative to Baber (2012) and by `21.86%` relative to `0.3649`. On clean `C₆`-free subgraphs of `Q₄`, the certificate achieves maximum observed value `36014547 / 100663296 ≈ 0.3577723801`, below the ceiling `36037459 / 100663296`.

## Repository layout

The package separates the minimal challenge interface from the bundled Kronecker SDP checker and the `Q₄` proof modules.

- `Challenge.lean` defines the seven core hypercube predicates and functions and states the single Comparator-checked master theorem `hypercube_c6_edge_density_exact`.
- `Solution.lean` imports `HypercubeC6Turan`.
- `HypercubeC6Turan.lean` re-exports the library modules.
- `HypercubeC6Turan/ChallengeDefs.lean` holds the seven core definitions byte-identical to the definition prefix of `Challenge.lean`.
- `HypercubeC6Turan/Defs.lean` re-exports `ChallengeDefs`, proves coordinate-flip lemmas, defines oriented `k`-subcubes `OrientedSubcube k n`, proves `card_orientedSubcube`, proves pullback preservation `OrientedSubcube.pullback_isC6Free`, and proves `edgeCount_eq_card_oriented1`.
- `HypercubeC6Turan/ZeroDensity.lean` proves `card_dirtyOrientedQ2_le` and `dirtyOrientedQ2_density_le`, bounding the fraction of dirty `Q₂` faces by `4 / (n - 1)`.
- `HypercubeC6Turan/KroneckerSDP/Core.lean` defines zero-import pure-`Nat` Kronecker polynomial packing and range checkers.
- `HypercubeC6Turan/KroneckerSDP/Sound.lean` proves exactness of Horner unpacking, Kronecker dot products, integer Gram quadratic-form nonnegativity, and range-checker soundness.
- `HypercubeC6Turan/Core.lean` defines the integer certificate constants, bitwise-free `Q₂`, `Q₃`, and `Q₄` incidence tables, packed table accessors, and the unrolled 24-face leaf evaluator.
- `HypercubeC6Turan/CertData.lean` stores the packed integer Gram factors, `u₂` upper-bound tables, canonical `Q₃` upper-bound tables, and branch-and-bound shard lists.
- `HypercubeC6Turan/CertU2Check.lean` verifies all 12,339 upper-triangular `(i ≤ j)` clean `Q₂`-to-`Q₃` Gram bounds and diagonal bounds via `decide +kernel`.
- `HypercubeC6Turan/CertTablesCheck.lean` checks table consistency, stabilizer column symmetries, and branch-and-bound coverage via `decide +kernel`.
- `HypercubeC6Turan/CertMath.lean` lifts the checked tables and `KroneckerSDP` certificates to quantified integer inequalities on `Q₂`, `Q₃`, and `Q₄` masks.
- `HypercubeC6Turan/Shard*.lean` (24 files) verify all clean `C₆`-free `Q₄` configurations across the 12 surviving canonical `Q₃` root orbits via `decide +kernel`.
- `HypercubeC6Turan/Geometry.lean` connects `SimpleGraph (QVert k)` pullbacks to integer bitmasks and proves `Aut(Q₄)`-invariance of the test function `ψ` and of the dirty-face count.
- `HypercubeC6Turan/Sound.lean` combines the 24 verified shards with `Aut(Q₄)` symmetry and dirty-face slack `G_DIRTY = 236320301` to prove `any_c6free_q4_psi_le`.
- `HypercubeC6Turan/Averaging.lean` averages `any_c6free_q4_psi_le` over all oriented `Q₄` subcubes of `Qₙ` to prove the master theorem `hypercube_c6_edge_density_exact`.
- `HypercubeC6Turan/Main.lean` derives the eight immediate finite-`n` and asymptotic corollaries from `hypercube_c6_edge_density_exact`.
- `PROOF.md` explains the mathematical argument step by step with Lean cross-references.
- `comparator.json`, `formalization.yaml`, and `.zenodo.json` supply Palomar Comparator and Zenodo metadata.

## Verification

Build the challenge and solution targets with Lean 4.35.0 and run Palomar Comparator from the repository root:

```bash
lake exe cache get
lake build Challenge Solution
lake comparator --paranoid --config comparator.json
```

Read [PROOF.md](PROOF.md) for the mathematical exposition behind each module.
