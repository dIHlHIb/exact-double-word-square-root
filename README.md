# The unique worst case of double-word square root at each precision

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Binary64 inputs](vectors.csv)

**Lean status.** The main theorem is proved in Lean for every p ≥ 5 in a normalized integer form (1 ≤ x < 4, squared ratios). The passage to real square roots and the scaling by powers of four are not formalized. See [Lean verification](#lean-verification).

## Prior work

[Lefèvre, Louvet, Muller, Picot and Rideau, Algorithm 8 and Theorem 3.6](https://doi.org/10.1145/3568672) proved the bound (25/8)u². Their [sharpness calculation](https://www.academia.edu/143587102/Accurate_Calculation_of_Euclidean_Norms_Using_Double_word_Arithmetic) gives the input and the output used below, including the expansion (25/8)u² − (343/8)u³ + O(u⁴). This already establishes asymptotic optimality. [Kairn, Sqrt2.v](https://github.com/danielepanozzo/kairn/blob/main/proofs/theories/Sqrt2.v) proves a bound including gradual underflow. See also [Boldo et al.](https://guillaume.melquiond.fr/doc/23-actanum.pdf).

The result here is that the published example is **the unique worst case at each precision**, up to scaling. The proof localizes the high word and determines which way the correction must round. We found no prior proof of this finite-precision property.

## Result

Use binary precision p ≥ 5, u = 2⁻ᵖ, unbounded exponents and nearest-even rounding. Let X = x+a > 0 where both words belong to the format and RN(X) = x. In SQRTDWtoDW compute

    s = RN(sqrt(x))         e = FMA(−s,s,x)
    r = RN(e+a)             b = RN(r/(2s))
    h = RN(s+b)             l = RN(b−RN(h−s))

The largest possible value of |(h+l)/sqrt(X) − 1|, using the real sum of the output pair, is

    (1 + 7u/2 − 6u²) / sqrt(1 + 7u − 6u²) − 1.

Every maximizing pair equals (1+6u, u−6u²) multiplied by an integer power of four. The maximum divided by u² is about 2.047872 at p = 5, 2.527647 at p = 6, 3.104144 at p = 11 and 3.124999999999995240 at p = 53.

## Reproduction

Run in this directory with a POSIX shell, Python 3.9 or later with assertions enabled, and a C11 compiler named cc supporting signed 128-bit integers, binary64, sqrt and fma. The test uses no external packages or network and should take well under five minutes on a laptop.

```sh
sh reproduce.sh
```

- [check.py](check.py) reproduces Section 5 by exact rational comparisons. All square roots used in decisions reduce to integer square roots and comparisons with squared endpoints. Of 96 possible high words across the two small precisions, four survive. At those high words the 32 candidate correction cells have explicit least admissible low words. One hit occurs at each precision. The program also verifies the polynomial comparisons in the analytic proof and tests the construction and perturbations at p = 5 through 200. Decimal arithmetic is for display only.
- [native.c](native.c) independently covers all inputs at p = 5 through 8 after normalization to 1 ≤ x < 4. It uses the integer computation below, followed by actual binary64 arithmetic on [three input rows](vectors.csv). Each row is x,a in hexadecimal. The first is the known family at p = 53, the other two change a by one spacing in either direction. The script compares all six rounded words against the rational model. Running Python alone skips these checks.
- To rebuild the paper run `pdflatex paper.tex` twice in a standard TeX Live installation.

### Independent enumeration

With N = 2ᵖ and g = u², the C program visits every normalized low of magnitude at least g and both signs. For each high word it also covers [−g,g] by eight closed intervals of width g/4. On a fixed high word, X and Z = s+b are positive and nondecreasing in a. On [L,U] the ratio Z²/X is bounded below by Z(L)²/X(U) and above by Z(U)²/X(L). Each lower bound exceeds or equals (1−2g)². Every upper bound is strictly below the proposed maximum squared ratio except at one singleton. This certifies arbitrarily tiny low words, including zero.

| p | Singletons | Intervals | Hits |
|---|---:|---:|---:|
| 5 | 5,632 | 256 | 1 |
| 6 | 26,624 | 512 | 1 |
| 7 | 122,880 | 1,024 | 1 |
| 8 | 557,056 | 2,048 | 1 |

The integer unit is 1/V with V = 4N⁴ ≤ 2³⁴. Input words and box endpoints are multiples of 2/N³. Rounding preserves this grid. A nonzero correction before division has magnitude at least 2/N³, so the quotient magnitude is at least 1/(2N³). Thus one spacing after rounding still spans at least one integer unit. Direct products for the squared ratio comparisons are bounded by 64V³, within signed 128-bit range. The lower comparison also fits since N⁴ = V/4.

## Lean verification

Lean proves the main theorem for every p ≥ 5 in a normalized integer model. It does not prove the statement about real square roots directly. Run `sh check.sh` with Lean 4.19.0 and Std. For 1 ≤ x < 4, Lean proves the bound on Z²/X, the exact equality condition, strict separation of underestimates and attainment in the same nearest-even model. The model includes every rounding in the algorithm and permits arbitrary dyadic denominators for the low word. The real interpretation of the squared comparisons and the scaling by powers of four are argued only on paper. The paper was written before this addition. Its sentence "The proof has not been formalized" refers to the paper's proof. See [STATUS.md](STATUS.md).

## Limits

The proof for p ≥ 7 is analytic. The five- and six-bit endpoints use a reproducible finite comparison. Exponents must allow every step to agree with the idealized model. Underflow, overflow, another tie rule, rounding the returned sum or changing the correction requires separate analysis. No improvement in speed or typical error is claimed.

## Authorship, review and license

Author dIHlHIb. AI systems were used extensively to produce the proofs, programs and text. An independent AI review re-derived the proof, had one justification in Section 4 corrected, and confirmed the maximum and its uniqueness for 5 ≤ p ≤ 8 with a separate exact program. No human expert or journal has reviewed this work.

[License](LICENSE) covers code under MIT and paper and prose under CC BY 4.0. [Citation metadata](CITATION.cff).
