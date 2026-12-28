# Lean coverage

dIHlHIb

**Scaled maximum.** For every p ≥ 5, `Square.RealError.maximum` proves the proposition `exactMaximum p` in [Values.lean](lean/Values.lean). The representation uses integer coordinates for dyadic words and rational cuts for real magnitudes. The extension was AI-generated and has had no human review.

Use Lean 4.19.0 with Std. Run `sh check.sh` for the proofs, printed dependencies and three negative tests. No uses of `native_decide`. MIT covers code and tests, CC BY 4.0 covers text.

## The Section 2 maximum

- **PROVED** — `Square.all_precisions` proves the normalized squared-ratio bound for every p ≥ 5, both directions of equality, positivity and strict separation of underestimates. `Square.winner` supplies normalized inputs satisfying all the hypotheses and producing the proposed output at every such precision. Both use `Square.Algorithm`. The concrete traces in `Square.Endpoints.small_example` and `Square.operations_example` illustrate the five-bit and seven-bit cases.
- **PROVED** in the scaled format model. [ZOrder.lean](lean/ZOrder.lean) defines the order argument for all rational tests, with an explicit separating rational when a squared inequality is strict. [ZScale.lean](lean/ZScale.lean) proves the midpoint comparison and the equivalence of the physical and normalized rounding cells. [ZTheorem.lean](lean/ZTheorem.lean) combines these with the normalized theorem and the winning trace.

## Reading the scaled statement

Write λ = u/v with u and v positive integer powers of two. This ranges over all integer powers of two, including negative exponents. The input words have values λ²x/n² and λ²a/(n²z). The first is in [λ²,4λ²), and x is a multiple of four on the binary high-word grid. The root word is λs/n, and the output words are λH/(n²z) and λL/(n²z). The common power-of-two denominator z is arbitrary. It must clear every dyadic mesh in the run. This permits arbitrarily tiny nonzero low words.

The root comparison uses the physical high word. Each even index from n through 2n competes with s. A closed midpoint tie would imply equality of an odd square with a multiple of four. The proof excludes it. For the other roundings, `clearFactor` preserves the exact binade, midpoint and parity tests. In particular, the division guard uses the scaled residual divided by twice the scaled root.

For a positive rational R, `above R i j` tests i/j < √R and `below` tests √R < i/j on nonnegative rational arguments. With positive output Z and input X, `error (ratio X Z)` is the set of nonnegative rationals strictly below |Z/√X−1|. Set inclusion gives the bound. Equality is equivalent to the two physical input words being λ² times the stated pair. The reference ratio squared is U²/(4n²D). The proof `transfer` also shows that this ratio exceeds one.

**Representation boundary.** The input binade and common dyadic denominator are part of the representation. Choosing the binade for a given external binary format value and taking a common denominator for finitely many dyadic meshes are conventional encodings explained here. Lean does not construct them from an independent real-number or hardware floating-point library. It reasons about every trace satisfying the format rules and proves existence for the winning pair. It does not prove totality of a separate executable implementation.

Take n = N = 2^p, g = u². The high x is in units of g and s in units of u. For a, e, r, b, H, d and L use units of g/z, where z is a positive power of two chosen to clear all word and mesh denominators. H and L are the two returned words and d the intermediate rounded difference. With X = xz+a and Z = H+L in these coordinates the physical squared ratio is Z²/(n²Xz). `U n` is twice the winning output in g units. `D n` is the winning input in g units. The target squared ratio is U²/(4n²D).

The lower comparison uses c = B/(A n²) with 0 < c < 1. The proof places every squared ratio above (1−c)² and the winning ratio above (1+c)². It uses B/A = 2 at five and six bits and 8/3 thereafter. Thus underestimates have strictly smaller absolute relative error.

`Square.Round n y d v` compares y/d to the two midpoints about v on the mesh of the exact argument, with ties to even. At exact powers it uses the binade immediately below. The zero case is explicit. `Algorithm` requires RN(x+a) = x, a representable low, the even root index and its squared midpoint cell. An odd square cannot equal a normalized high word on this grid. `Square.inputs` derives the high-word grid and low bounds, including the asymmetric gap at 2.

## Derivation and cases

- **PROVED** — `Square.exact_residual` proves representability of the fused residual. `Square.derive` derives the Section 3 constraints in `Square.Basic`. `Square.fast` proves that the returned sum is exactly s+b in physical units. `Square.positive_output` gives its sign.
- **PROVED** — for n ≥ 128, `Square.normalized` works even on the larger input domain `Square.Input`. Above and including 2 the high need only be divisible by 4 in g units. Both outer low endpoints are allowed without high-word parity filtering. `Square.bound_iff` and `Square.unique_maximum` handle the optimization. `Square.underestimate` gives the lower comparison. `Square.squared_identity` and `Square.winner_value` give the squared statistic W and its maximum C/(4D), where C = 25n²−168n+144 is a local polynomial distinct from the Section 2 coefficient.
- **PROVED** — for n = 32 and 64, `Square.Endpoints.normalized_small` handles arbitrary allowed lows. `Square.Endpoints.table` applies the kernel evaluations `rows32` and `rows64` to any high word. The proof uses direct squared comparisons, splitting the residual cells where the coarse bound is insufficient. It accounts for the parity of the left midpoint and bounds every low in a given cell.
- **PROVED** — a separate check of Section 5. `Cells.high_table` checks the two cutoffs, all 96 enclosures and the survivor test for V. `Cells.sound` proves the scan correct. `Cells.certificate`, `Cells.all_cells`, `Cells.winners` and `Cells.larger_low` verify the 32 least-low comparisons, correction parity, winning cells and strict decrease for larger lows with the same output. Index j starts at zero. `Cells.low` uses g/N units.
- **NOT covered** — the paper's real-variable budget derivation, runner-up values, independent C enumeration and hardware checks.
