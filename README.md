# stendhal-lean

Zero-dependency **Lean 4 (`v4.23.0`)** formalization of exact crystal structure, shell periodicity, and deterministic sequential adsorption (jamming) densities for greedy spiral chess-piece / $(a,b)$-leaper placement on $\mathbb{Z}^2$ (OEIS `A308885`, `A308884`, and the general $(a,0)$ and $(a,a)$ leaper families).

## Headline Machine-Verified Results

| Module | Theorem | Mathematical Content |
| :--- | :--- | :--- |
| `Stendhal/Spiral.lean` | `spiralIdx_spiralCoord`, `spiralCoord_spiralIdx` | Closed-form bijection between $\mathbb{Z}^2$ and $\mathbb{N}$ for the OEIS counterclockwise square spiral (`A274641` / `A308884`). |
| `Stendhal/LFMIS.lean` | `lfmis_unique` | Universal uniqueness characterization of the Lexicographically First Maximal Independent Set (LFMIS) under `spiralIdx`: independence + backward domination $\iff$ equality with `lfmis`. |
| `Stendhal/Orthogonal.lean` | `orth_eq_lfmis`, `orthPred_periodic`, `orthPred_shift_neg` | Complete classification of all orthogonal $(a,0)$-leapers ($a \ge 1$): exact block-checkerboard formula, global $(2a,2a)$-periodicity, and exact density $1/2$ (zero spiral jamming loss). |
| `Stendhal/Diagonal.lean` | `diag_eq_lfmis`, `fers_eq_even_y`, `diagPred_periodic` | Complete classification of all diagonal $(a,a)$-leapers ($a \ge 1$): global $(2a,2a)$-periodicity, exact density $1/2$, and Fers $(1,1)$ specialization $y \equiv 0 \pmod 2$. |
| `Stendhal/Knight.lean` | `knight_eq_lfmis`, `knight_shell_count`, `knightBoxCount_exact_6m`, `knight_density_one_third_exact` | Unconditional resolution of N. J. A. Sloane's Feb 2026 open question on OEIS `A308885`: exact 4-quadrant $6 \times 6$ crystal + 4 period-6 seams + 53-knight core, exact period-6 shell counts for all $k \ge 7$, exact box count $C(6m) = 48m^2 + 5m$, and exact asymptotic jamming density $1/3$ (strict jamming loss vs. bipartite $1/2$). |
| `Stendhal/BackwardDegree.lean` | `not_both_earlier`, `backwardKnightDeg_le_four` | Universal antipodal non-simultaneity on the square spiral and exact backward-degree bound $\le 4$ for knights (explaining `A308884(n) ≤ 4`). |

## Verification

```bash
lake build
lake env lean Statements.lean
```

- Toolchain: `leanprover/lean4:v4.23.0`
- Dependencies: **None** (zero external packages)
- Axioms: Standard Lean 4 axioms only (`propext`, `Quot.sound` — zero `sorryAx`, zero `Lean.ofReduceBool` / `Lean.trustCompiler`).
