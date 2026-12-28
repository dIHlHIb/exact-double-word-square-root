/- dIHlHIb. AI-generated mathematics and code. No human review. -/
import Theorem
namespace Square.RealError
set_option maxHeartbeats 1200000

-- Positive rational magnitudes are represented by a numerator and a
-- positive denominator. The real root is specified by all its rational
-- comparisons. Only nonnegative rational test points are needed.
structure Fraction where
  num : Int
  den : Int

def above (X : Fraction) (a b : Int) := X.den*a*a < X.num*b*b
def below (X : Fraction) (a b : Int) := X.num*b*b < X.den*a*a

-- The full lower cut of |sqrt(R)-1| on nonnegative rationals.
-- For positive Z, R=Z²/X makes this |Z/sqrt(X)-1|.
def error (R : Fraction) (p q : Int) :=
  0 ≤ p ∧ 0 < q ∧ (above R (q+p) q ∨ (p < q ∧ below R (q-p) q))

def ratio (X Z : Fraction) : Fraction :=
  ⟨Z.num*Z.num*X.den,Z.den*Z.den*X.num⟩

-- λ = u/v, a power of two. The high binade index is part of the
-- input representation. Both input words have scale λ², both outputs λ.
structure Scale where
  u : Int
  v : Int
  left : Dyadic u
  right : Dyadic v

def inp (s : Scale) (n z y : Int) : Fraction :=
  ⟨y*s.u*s.u,n*n*z*s.v*s.v⟩
def result (s : Scale) (n z y : Int) : Fraction :=
  ⟨y*s.u,n*n*z*s.v⟩

-- Scale-free value (1+7/(2n)-6/n²)/sqrt(1+7/n-6/n²) before subtracting 1.
def optimum (n : Int) : Fraction := ⟨U n*U n,4*n*n*D n⟩

-- Compare the physical root to the midpoint of sλ/n and tλ/n for
-- every competing grid point. We even allow equality here.
def nearest (w : Scale) (n x s : Int) :=
  n ≤ s ∧ s ≤ 2*n ∧ s%2 = 0 ∧
  ∀ t : Int, n ≤ t → t ≤ 2*n → t%2 = 0 →
    (t < s → ¬ below (inp w n 1 x) ((s+t)*w.u) (2*n*w.v)) ∧
    (s < t → ¬ above (inp w n 1 x) ((s+t)*w.u) (2*n*w.v))

-- Rounding to coordinate j in a unit A/B, with z chosen fine enough
-- for the binade meshes as well as the words. Compare Y/D to j A/B.
def rn (n A B Y D j : Int) := Round n (Y*B) (D*A) j

-- Operations on physical quantities. X and the fused residual use unit
-- u²/(n²zv²), the correction and both returned words use u/(n²zv).
structure Run (w : Scale) (n z x a s e r b H d L : Int) : Prop where
  den : Dyadic z
  high : n*n ≤ x ∧ x < 4*n*n
  grid : x%4=0
  pos : 0 < x*z+a
  normal : rn n (w.u*w.u) (n*n*z*w.v*w.v) ((x*z+a)*(w.u*w.u)) (n*n*z*w.v*w.v) (x*z)
  low : rn n (w.u*w.u) (n*n*z*w.v*w.v) (a*(w.u*w.u)) (n*n*z*w.v*w.v) a
  root : nearest w n x s
  fused : rn n (w.u*w.u) (n*n*z*w.v*w.v) ((x-s*s)*z*(w.u*w.u)) (n*n*z*w.v*w.v) e
  add : rn n (w.u*w.u) (n*n*z*w.v*w.v) ((e+a)*(w.u*w.u)) (n*n*z*w.v*w.v) r
  divide : rn n w.u (n*n*z*w.v) (r*w.u*w.u*(n*w.v)) (n*n*z*w.v*w.v*(2*s*w.u)) b
  highOut : rn n w.u (n*n*z*w.v) ((s*n*z+b)*w.u) (n*n*z*w.v) H
  diff : rn n w.u (n*n*z*w.v) ((H-s*n*z)*w.u) (n*n*z*w.v) d
  lowOut : rn n w.u (n*n*z*w.v) ((b-d)*w.u) (n*n*z*w.v) L

def attainedAt (w : Scale) (n z x a : Int) :=
  let high := inp w n 1 x
  let low := inp w n z a
  high.num*(n*n*w.v*w.v) = (n*n+6*n)*w.u*w.u*high.den ∧
  low.num*(n*n*w.v*w.v) = (n-6)*w.u*w.u*low.den

def exactMaximum (p : Nat) :=
  let n : Int := 2^p
  ∀ w : Scale,
    (∀ z x a s e r b H d L : Int, Run w n z x a s e r b H d L →
      let X := inp w n z (x*z+a)
      let Z := result w n z (H+L)
      0 < X.num ∧ 0 < X.den ∧ 0 < Z.num ∧ 0 < Z.den ∧
      (∀ i j, error (ratio X Z) i j → error (optimum n) i j) ∧
      (error (ratio X Z) = error (optimum n) ↔ attainedAt w n z x a)) ∧
    ∃ s e r b H d L : Int, Run w n 1 (n*n+6*n) (n-6) s e r b H d L ∧
      error (ratio (inp w n 1 ((n*n+6*n)*1+(n-6))) (result w n 1 (H+L))) = error (optimum n)

end Square.RealError
#print axioms Square.RealError.exactMaximum
