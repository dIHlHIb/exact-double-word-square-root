import Std

/-! Section 5, finite comparisons. High words use units g, rounded
roots use units u, root enclosures use units 1/4096. In each surviving
cell the low and input total use units g/N. The output stays in g. -/
namespace Cells

def checkAll (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => checkAll p k && p k

theorem sound {p : Nat → Bool} {n i : Nat} (h : checkAll p n = true) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkAll,Bool.and_eq_true] at h
    by_cases he : i = n
    · exact he.symm ▸ h.2
    · exact ih h.1 (by omega)

-- Trial bits only supply candidates. The checker verifies their squares.
def trial (x : Nat) : Nat → Nat → Nat
  | 0, a => a
  | k+1, a =>
    let b := a + 2^k
    trial x k (if b*b ≤ x then b else a)

def high (n i : Nat) := if 2*i < n then n*n + 2*i*n else 4*i*n
def root (x : Nat) := 2*((trial x 9 0 + 1)/2)
def delta (a b : Nat) := a-b+(b-a)
def winX (n : Nat) := n*n+7*n-6
def winZ (n : Nat) := n*n+7*n/2-6
def frac (n : Nat) := if n = 32 then (4095,2000) else (5,2)

-- Compare V to C₀ after clearing the positive denominators.
def row (n i : Nat) : Bool :=
  let x := high n i
  let s := root x
  let K := 4096/n
  let d := if x ≤ 2*n*n then n else 2*n
  let e := if x < 2*n*n then n else 2*n
  let l := trial ((x-d)*K*K) 14 0
  let u := trial ((x+e)*K*K-1) 14 0 + 1
  let r := if max (delta (x-d) (s*s)) (delta (x+e) (s*s)) ≤ 4*n then 2 else 4
  let J := if s = n then 0 else 1
  let w := max (s*K-l) (u-s*K)
  let num := 4096*(n*(w*w+r*K*K) + 2*s*J*K*K)
  let den := l*2*s*K*K
  let (p,q) := frac n
  decide (K*n = 4096 ∧ 0 < l ∧ (s-1)^2 < x ∧ x < (s+1)^2 ∧
    l*l ≤ (x-d)*K*K ∧ (x-d)*K*K < (l+1)^2 ∧
    (u-1)^2 < (x+e)*K*K ∧ (x+e)*K*K ≤ u*u ∧
    (num*q ≥ den*p ↔ i = 3 ∨ i = 5) ∧
    (i = 3 ∨ i = 5 → s = n+i-1 ∧ s*s+n < x))

def cut (n : Nat) : Bool :=
  let (p,q) := frac n
  decide (winZ n ^ 2 * (q*n)^2 > (q*n*n+p)^2 * winX n)

theorem high_table (n i : Nat) (hn : n = 32 ∨ n = 64) (hi : i < n) :
    cut n = true ∧ row n i = true := by
  rcases hn with rfl|rfl
  · exact ⟨by decide +kernel,sound (by decide +kernel : checkAll (row 32) 32 = true) hi⟩
  · exact ⟨by decide +kernel,sound (by decide +kernel : checkAll (row 64) 64 = true) hi⟩

-- For survivors s=n+i-1. The least r above 2su has index 2s+4.
-- j starts at zero. d is in g units. The successor step at d is
-- 2*binade(d) in g/N units.
def binade (d : Nat) :=
  if d < 2 then 1 else if d < 4 then 2 else if d < 8 then 4
  else if d < 16 then 8 else if d < 32 then 16 else 32
def m (n i j : Nat) := 2*(n+i-1)+4*(j+1)
def mid (n i j : Nat) := m n i j - 2 + (n+i-1)^2 - high n i
def low (n i j : Nat) :=
  let d := mid n i j
  d*n + if m n i j % 8 = 0 then 0 else 2*binade d

-- The quotient of r by 2s lies on a binade of spacing 2g.
-- The checker tests both midpoints explicitly, including parity.
def correction (n i j : Nat) :=
  let den := 4*(n+i-1)
  let a := m n i j*n
  let k := a/den
  if 2*(a%den) > den ∨ (2*(a%den) = den ∧ k%2 = 1) then 2*(k+1) else 2*k

def out (n i j : Nat) := (n+i-1)*n + correction n i j

def sample (n i j : Nat) : Bool :=
  let s := n+i-1
  let R := m n i j
  let d := mid n i j
  let a := low n i j
  let b := correction n i j
  let z := out n i j
  let X := high n i*n+a
  let t := (high n i-s*s)*n+a
  let Y := R*n
  decide (0 < d ∧ d < n ∧ binade d ≤ d ∧ d < 2*binade d ∧
    d+high n i = R-2+s*s ∧ a < n*n ∧ 2*n < R ∧ R < 4*n ∧
    (delta Y t < 2*n ∨ delta Y t = 2*n ∧ R%8 = 0) ∧
    n ≤ b ∧ b < 2*n ∧ b%2 = 0 ∧
    (delta (2*s*b) (n*R) < 2*s ∨ delta (2*s*b) (n*R) = 2*s ∧ b%4 = 0) ∧
    0 < z ∧ 0 < X ∧ z*z*winX n*n ≤ winZ n*winZ n*X ∧
    (z*z*winX n*n = winZ n*winZ n*X ↔ i = 3 ∧ a = (n-6)*n))

def count (n i : Nat) := if i = 3 then n/4-2 else n/4-6

-- For these four rows the next midpoint is already at the cutoff.
def checked (n i : Nat) :=
  checkAll (sample n i) (count n i) && decide (n ≤ mid n i (count n i))

theorem certificate (n i : Nat) (hn : n = 32 ∨ n = 64) (hi : i = 3 ∨ i = 5) :
    checked n i = true := by
  rcases hn with rfl|rfl <;> rcases hi with rfl|rfl <;> decide +kernel

theorem all_cells (n i j : Nat) (hn : n = 32 ∨ n = 64) (hi : i = 3 ∨ i = 5)
    (hj : mid n i j < n) :
    sample n i j = true ∧
    (out n i j)^2 * winX n * n ≤ (winZ n)^2 * (high n i*n + low n i j) ∧
    ((out n i j)^2 * winX n * n = (winZ n)^2 * (high n i*n + low n i j) ↔
      i = 3 ∧ low n i j = (n-6)*n) := by
  have h := certificate n i hn hi
  simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
  have lt : j < count n i := by
    have ht := h.2
    unfold mid m at hj ht
    omega
  have h0 := sound h.1 lt
  refine ⟨h0,?_⟩
  simp only [sample, decide_eq_true_eq] at h0
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu,he⟩ := h0
  simpa only [Nat.pow_two] using And.intro hu he

-- Reusing the same output with a larger low makes the squared ratio
-- strictly smaller. Lows here can have an arbitrary denominator.
theorem larger_low {n i j A z : Nat} (_hz : 0 < z)
    (hn : n = 32 ∨ n = 64) (hi : i = 3 ∨ i = 5)
    (hj : mid n i j < n) (ha : low n i j*z < A) :
    (out n i j)^2 * winX n * n*z < (winZ n)^2 * (high n i*n*z + A) := by
  have h := Nat.mul_le_mul_right z (all_cells n i j hn hi hj).2.1
  rw [Nat.mul_assoc ((winZ n)^2), Nat.add_mul] at h
  have hp : 0 < (winZ n)^2 := by rcases hn with rfl|rfl <;> decide
  exact Nat.lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left ha _) hp)

theorem winners :
    (m 32 3 4,low 32 3 4) = (88,26*32) ∧
    (m 64 3 12,low 64 3 12) = (184,58*64) := by decide +kernel

end Cells
#print axioms Cells.high_table
#print axioms Cells.certificate
#print axioms Cells.all_cells
#print axioms Cells.larger_low
#print axioms Cells.winners
