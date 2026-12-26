# Lean coverage

dIHlHIb

**Main theorem: proved in a normalized integer model, not for real inputs.** For every p ≥ 5, `Square.all_precisions` proves the Section 2 maximum and its unique maximizer for 1 ≤ x < 4 with squared ratios. Interpreting this for real square roots, real-format executions and scaling by powers of four is NOT covered.

Use Lean 4.19.0 with Std. Run `sh check.sh` for the proofs, printed dependencies and three negative tests. No uses of `native_decide`. MIT covers code and tests, CC BY 4.0 covers text.

## The Section 2 maximum

- **PROVED** — `Square.all_precisions` proves the normalized squared-ratio bound for every p ≥ 5, both directions of equality, positivity and strict separation of underestimates. `Square.winner` supplies normalized inputs satisfying all the hypotheses and producing the proposed output at every such precision. Both use `Square.Algorithm`. The concrete traces in `Square.Endpoints.small_example` and `Square.operations_example` illustrate the five-bit and seven-bit cases.
- **PROVED in part** — the theorem for arbitrary real inputs. Interpreting squared comparisons as comparisons of real square roots, clearing denominators for a real-format execution and scaling by powers of four are **NOT covered**.

Take n = N = 2^p, g = u². The high x is in units of g and s in units of u. For a, e, r, b, H, d and L use units of g/z, where z is a positive power of two chosen to clear all word and mesh denominators. H and L are the two returned words and d the intermediate rounded difference. With X = xz+a and Z = H+L in these coordinates the physical squared ratio is Z²/(n²Xz). `U n` is twice the winning output in g units. `D n` is the winning input in g units. The target squared ratio is U²/(4n²D).

The lower comparison uses c = B/(A n²) with 0 < c < 1. The proof places every squared ratio above (1−c)² and the winning ratio above (1+c)². It uses B/A = 2 at five and six bits and 8/3 thereafter. Thus underestimates have strictly smaller absolute relative error.

`Square.Round n y d v` compares y/d to the two midpoints about v on the mesh of the exact argument, with ties to even. At exact powers it uses the binade immediately below. The zero case is explicit. `Algorithm` requires RN(x+a) = x, a representable low, the even root index and its squared midpoint cell. An odd square cannot equal a normalized high word on this grid. `Square.inputs` derives the high-word grid and low bounds, including the asymmetric gap at 2.

## Derivation and cases

- **PROVED** — `Square.exact_residual` proves representability of the fused residual. `Square.derive` derives the Section 3 constraints in `Square.Basic`. `Square.fast` proves that the returned sum is exactly s+b in physical units. `Square.positive_output` gives its sign.
- **PROVED** — for n ≥ 128, `Square.normalized` works even on the larger input domain `Square.Input`. Above and including 2 the high need only be divisible by 4 in g units. Both outer low endpoints are allowed without high-word parity filtering. `Square.bound_iff` and `Square.unique_maximum` handle the optimization. `Square.underestimate` gives the lower comparison. `Square.squared_identity` and `Square.winner_value` give the squared statistic W and its maximum C/(4D), where C = 25n²−168n+144 is a local polynomial distinct from the Section 2 coefficient.
- **PROVED** — for n = 32 and 64, `Square.Endpoints.normalized_small` handles arbitrary allowed lows. `Square.Endpoints.table` applies the kernel evaluations `rows32` and `rows64` to any high word. The proof uses direct squared comparisons, splitting the residual cells where the coarse bound is insufficient. It accounts for the parity of the left midpoint and bounds every low in a given cell.
- **PROVED** — a separate check of Section 5. `Cells.high_table` checks the two cutoffs, all 96 enclosures and the survivor test for V. `Cells.sound` proves the scan correct. `Cells.certificate`, `Cells.all_cells`, `Cells.winners` and `Cells.larger_low` verify the 32 least-low comparisons, correction parity, winning cells and strict decrease for larger lows with the same output. Index j starts at zero. `Cells.low` uses g/N units.
- **NOT covered** — the paper's real-variable budget derivation, runner-up values, independent C enumeration and hardware checks.
