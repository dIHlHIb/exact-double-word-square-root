import Maximum

/-! Direct squared comparisons for p=5 and p=6, separate from
the Section 5 tables. Coordinates are those in Maximum. -/
namespace Square.Endpoints
-- Distribute integer products and sort factors before linear arithmetic.
local macro "polys" : tactic => `(tactic| (
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

def scan (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | i+1 => scan f i && f i

private theorem sound {f : Nat → Bool} {n i : Nat} (h : scan f n = true)
    (hi : i < n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [scan,Bool.and_eq_true] at h
    by_cases e : i = n
    · rw [e]; exact h.2
    · exact ih h.1 (by omega)

def high (n : Int) (i : Nat) : Int :=
  if 2*(i:Int) < n then n*n+2*i*n else 4*i*n

-- Trial bits supply a root index. Each row checks its cell.
def search (x : Int) : Nat → Int → Int
  | 0, s => s
  | k+1, s =>
    let t := s + 2^k
    search x k (if t*t ≤ x then t else s)
def root (x : Int) := 2*((search x 9 0+1)/2)
def left (n x : Int) := if x ≤ 2*n*n then n else 2*n
def right (n x : Int) := if x < 2*n*n then n else 2*n
def span (n x s : Int) := max (s*s-x+left n x) (x-s*s+right n x)
def err (n x s : Int) := if span n x s ≤ 2*n then 1 else if span n x s ≤ 4*n then 2 else 4
def divCap (n s : Int) := if s=n then 0 else 2*s
def V (n x s : Int) := n*err n x s+divCap n s
def Q (n x s : Int) := n*(span n x s+err n x s)+divCap n s

-- Bound the linear part by V and |2Sb| by Q. If the box is too
-- wide, split off |r| ≤ 2S and test the remaining coarse r cells.
def simple (n x s : Int) : Bool :=
  let w := 2*s
  decide (4*D n*(n*V n x s*(w*w)+Q n x s*Q n x s) < C n*(x-left n x)*(w*w)
      ∧ x ≠ n*n+6*n)

def row (n x s : Int) : Bool :=
  let y := x-left n x
  decide (n ≤ s ∧ s%2=0 ∧ (s-1)*(s-1) < x ∧ x < (s+1)*(s+1) ∧ 0 < y ∧
    0 < C n ∧ 0 < D n ∧ n*n*n*V n x s < (4*n*n-4)*y ∧
    (simple n x s = true ∨
     (x < 2*n*n ∧ err n x s = 2 ∧ span n x s+2 ≤ 4*n ∧
      (x = n*n+6*n → s=n+2) ∧
      4*D n*(n*(2*n+s)+(n+1)*(n+1)) < C n*y)))

-- At r=4k the low is at least d. Odd k excludes equality at the
-- left midpoint. Above u/2 the low is integral in g.
def mid (x s k : Int) := 4*k-2-(x-s*s)
def adjusted (n x s k : Int) :=
  let d := mid x s k
  if k%2=1 ∧ n < 2*d then d+1 else d
def least (n x s k : Int) := max (-n) (adjusted n x s k)
def idx (n s k : Int) := (n*k+s/2)/s
def cell (n x s k : Int) : Bool :=
  let j := idx n s k
  let d := least n x s k
  let z := s*n+2*j
  decide ((4*k < -2*s ∨ 2*s < 4*k) → (4*k ≤ span n x s+2 ∧ -(span n x s+2) ≤ 4*k) →
    (-2*s < 4*s*j-4*n*k ∧ 4*s*j-4*n*k < 2*s ∧
    (d ≤ n → 4*D n*(z*z) ≤ U n*U n*(x+d) ∧
     (4*D n*(z*z) = U n*U n*(x+d) ↔ x = n*n+6*n ∧ d=n-6) ∧
     (x = n*n+6*n → 4*k = 3*n-8 → d = n-6))))

def verify (n : Int) (i : Nat) : Bool :=
  let x := high n i
  let s := root x
  row n x s && (simple n x s ||
    scan (fun j => cell n x s (j-n)) (2*n+1).toNat)

set_option maxRecDepth 4096
theorem rows32 : scan (verify 32) 32 = true := by decide +kernel
theorem rows64 : scan (verify 64) 64 = true := by decide +kernel


variable {n x s z r b a t : Int}

-- P is 2Sb−nt, L is a lower bound for X/z and w is a positive
-- multiplier on b. The comparison is homogeneous in z.
private theorem box {P L X w q v c d : Int} (hn : 0 < n) (hz : 0 < z)
    (hw : 0 < w) (hc : 0 < c) (hd : 0 < d)
    (h : d*(n*v*(w*w)+q*q) < c*L*(w*w))
    (hl : L*z ≤ X) (hp : P ≤ v*z) (hb : Within (w*b) (q*z)) :
    d*(n*z*P+b*b) < c*(X*z) := by
  obtain ⟨h₁,h₂⟩ := hb
  have h3 := Int.mul_nonneg (show 0 ≤ q*z-w*b by omega) (show 0 ≤ q*z+w*b by omega)
  have h4 := Int.mul_le_mul_of_nonneg_left hp
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hn hz) (Int.mul_pos hw hw)))
  have h5 : (w*w)*(n*z*P+b*b) ≤ (n*v*(w*w)+q*q)*(z*z) := by polys
  have h6 := Int.mul_le_mul_of_nonneg_left h5 (Int.le_of_lt hd)
  have h7 := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hz hz)
  have h8 := Int.mul_le_mul_of_nonneg_left hl
    (Int.le_of_lt (Int.mul_pos (Int.mul_pos hc (Int.mul_pos hw hw)) hz))
  apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (Int.mul_pos hw hw))
  polys

private theorem floorBound {P X L v : Int} (hn : 32 ≤ n) (hz : 0 < z)
    (hl : L*z ≤ X) (hp : -(v*z) ≤ P) (h : n*n*n*v < (4*n*n-4)*L) (b : Int) :
    -(4*n*n-4)*(X*z) < n*n*(n*z*P+b*b) := by
  have hn' : 0 < n := by omega
  have h0 := Int.mul_pos hn' hn'
  have h1 := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt hn')
  have hh : 0 < 4*n*n-4 := by polys
  have h2 := Int.mul_le_mul_of_nonneg_left hl (Int.le_of_lt (Int.mul_pos hh hz))
  have h3 := Int.mul_le_mul_of_nonneg_left hp
    (Int.le_of_lt (Int.mul_pos h0 (Int.mul_pos hn' hz)))
  have h4 := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hz hz)
  have h5 : 0 ≤ b*b := by
    by_cases h : 0 ≤ b
    · exact Int.mul_nonneg h h
    · have := Int.mul_nonneg (show 0 ≤ -b by omega) (show 0 ≤ -b by omega)
      polys
  have h6 := Int.mul_nonneg (Int.le_of_lt h0) h5
  polys

-- Any index passing the two scans has the stated bounds. The
-- root finder need not be trusted, since the root cell is unique.
theorem table {i : Nat} (hn : n=32 ∨ n=64) (hi : (i:Int) < n)
    (hx : x = high n i) (hs : n ≤ s ∧ s%2=0)
    (hcell : (s-1)*(s-1) < x ∧ x < (s+1)*(s+1)) :
    row n x s = true ∧ (simple n x s = true ∨
      ∀ k : Int, -n ≤ k → k ≤ n → cell n x s k = true) := by
  have h : verify n i = true := by
    rcases hn with rfl|rfl
    · exact sound rows32 (by omega)
    · exact sound rows64 (by omega)
  simp only [verify,← hx,Bool.and_eq_true,Bool.or_eq_true] at h
  have h1 := h.1
  simp only [row,decide_eq_true_eq] at h1
  obtain ⟨ha,hb,hc,hd,_⟩ := h1
  have h2 : root x = s := by
    by_cases h3 : s < root x
    · have := Int.mul_self_le_mul_self (show 0 ≤ s+1 by omega)
        (show s+1 ≤ root x-1 by omega)
      omega
    by_cases h4 : root x < s
    · have := Int.mul_self_le_mul_self (show 0 ≤ root x+1 by omega)
        (show root x+1 ≤ s-1 by omega)
      omega
    omega
  rw [h2] at h
  refine ⟨h.1,?_⟩
  rcases h.2 with e|e
  · exact Or.inl e
  · right
    intro k hl hu
    have h3 := sound e (show (k+n).toNat < (2*n+1).toNat by omega)
    simpa only [show ((k+n).toNat:Int)-n = k by omega] using h3


-- A rounded result remains within a representable binade boundary.
private theorem boundary {w y : Int} (hn : 0 < n) (hw : Dyadic w)
    (h : Round n y 1 r) (hy : Within y (n*w)) : Within r (n*w) := by
  have hp := Int.mul_pos hn (pos_pow hw)
  rcases h with ⟨_,e⟩|⟨m,j,hm,hl,_,ha,hb,he,_⟩
  · constructor <;> omega
  have hu : m ≤ w := by
    by_cases hh : w < m
    · obtain ⟨k,hk,hk'⟩ := nested hw hm hh
      have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
        (show 0 ≤ 2*w by have := pos_pow hw; omega)
      have ht := Int.mul_le_mul_of_nonneg_left (show 2*w ≤ m by omega) (Int.le_of_lt hn)
      rw [Int.mul_left_comm n] at ht
      unfold Within at hy
      omega
    · omega
  have h1 := Int.mul_le_mul_of_nonneg_left hu (Int.le_of_lt hn)
  have h2 := Int.mul_le_mul_of_nonneg_right ha (Int.le_of_lt (pos_pow hm))
  have h3 := Int.mul_le_mul_of_nonneg_right hb (Int.le_of_lt (pos_pow hm))
  rw [Int.neg_mul] at h2
  constructor <;> omega

private theorem ranges (h : Basic n z s x a r b) (edge : x = 2*n*n → -(n*z) ≤ a) :
    (x-left n x)*z ≤ x*z+a ∧ Within ((x-s*s)*z+a) (span n x s*z) := by
  have hz := h.den
  have h1 : -(left n x*z) ≤ a ∧ a ≤ right n x*z := by
    unfold left right
    by_cases e : x < 2*n*n
    · rw [if_pos (by omega),if_pos e]
      exact h.low e
    · rw [if_neg e]
      have := h.total
      unfold Within at this
      split
      · exact ⟨edge (by omega),this.2⟩
      · exact this
  have hu := Int.mul_le_mul_of_nonneg_right
    (show s*s-x+left n x ≤ span n x s from Int.le_max_left _ _) (Int.le_of_lt hz)
  have hv := Int.mul_le_mul_of_nonneg_right
    (show x-s*s+right n x ≤ span n x s from Int.le_max_right _ _) (Int.le_of_lt hz)
  obtain ⟨_,_⟩ := h1
  refine ⟨?_,?_,?_⟩ <;> polys

private theorem round_bounds (h : Basic n z s x a r b) (hz : Dyadic z)
    (hr : Round n ((x-s*s)*z+a) 1 r)
    (hspan : Within ((x-s*s)*z+a) (span n x s*z)) :
    Within (r-((x-s*s)*z+a)) (err n x s*z) ∧
    Within r ((span n x s+err n x s)*z) ∧
    Within (2*s*b-n*((x-s*s)*z+a)) (V n x s*z) ∧
    Within (2*s*b) (Q n x s*z) := by
  have hn := h.min
  have hn' : 0 < n := by omega
  have hp := h.den
  have hs := h.roots.1
  obtain ⟨ht,ht'⟩ := hspan
  have he : Within (r-((x-s*s)*z+a)) (err n x s*z) := by
    unfold err
    split
    · rename_i e
      have := Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt hp)
      obtain ⟨_,_⟩ := (cap hn' (by decide) (twice hz) hr (by constructor <;> polys)).1
      constructor <;> omega
    · split
      · rename_i e
        have := Int.mul_le_mul_of_nonneg_right e (Int.le_of_lt hp)
        obtain ⟨_,_⟩ := (cap hn' (by decide) (twice (twice hz)) hr
          (by constructor <;> polys)).1
        constructor <;> omega
      · exact h.bigE
  have hh : Within (2*s*b-n*r) (divCap n s*z) := by
    unfold divCap
    split
    · rename_i e
      have eq := h.exactDiv e
      rw [e,← eq]
      constructor <;> polys
    · exact h.divErr
  have hv := Int.mul_le_mul_of_nonneg_left he.1 (Int.le_of_lt hn')
  have hu := Int.mul_le_mul_of_nonneg_left he.2 (Int.le_of_lt hn')
  have h1 := Int.mul_le_mul_of_nonneg_left ht (Int.le_of_lt hn')
  have h2 := Int.mul_le_mul_of_nonneg_left ht' (Int.le_of_lt hn')
  obtain ⟨_,_⟩ := hh
  refine ⟨he,?_,?_,?_⟩
  · rw [Int.add_mul]
    obtain ⟨_,_⟩ := he
    constructor <;> omega
  · unfold V
    constructor <;> polys
  · unfold Q
    constructor <;> polys

private theorem tight (h : Basic n z s x a r b) (hz : Dyadic z)
    (hb : Round n (n*r) (2*s) b) (hr : Within r (2*s*z))
    (he : Within (r-((x-s*s)*z+a)) (2*z)) :
    2*s*b-n*((x-s*s)*z+a) ≤ (2*n+s)*z ∧ Within b ((n+1)*z) := by
  have hn := h.min
  have hs := h.roots.1
  have hp := h.den
  have hn' : 0 < n := by omega
  have hr1 := Int.mul_le_mul_of_nonneg_left hr.1 (Int.le_of_lt hn')
  have hr2 := Int.mul_le_mul_of_nonneg_left hr.2 (Int.le_of_lt hn')
  obtain ⟨_,_⟩ := (cap hn' (show 0 < 2*s by omega) hz hb (by constructor <;> polys)).1
  have := Int.mul_le_mul_of_nonneg_left he.2 (Int.le_of_lt hn')
  refine ⟨by polys,?_⟩
  constructor <;> apply Int.le_of_mul_le_mul_left _ (show 0 < 2*s by omega) <;> polys


private theorem above_midpoint {k : Int}
    (h : Basic n z s x a r b) (hx : x < 2*n*n) (hk : r = 4*k*z) :
    adjusted n x s k*z ≤ a := by
  have hz := h.den
  have hr := (h.smallE hx).2
  have hd : mid x s k*z ≤ a := by
    unfold mid
    rw [hk] at hr
    polys
  simp only [adjusted]
  split
  · rename_i h0
    have h1 := Int.mul_lt_mul_of_pos_right h0.2 hz
    have h2 : n*z < 2*a := by rw [Int.mul_assoc] at h1; omega
    obtain ⟨m,hm⟩ := h.lowGrid hx (by intro hv; have := hv.2; omega)
    rw [hm] at hd
    have h3 := Int.le_of_mul_le_mul_right hd hz
    by_cases h4 : mid x s k = m
    · have eq : r-((x-s*s)*z+a) = 2*z := by rw [hm,← h4,hk]; unfold mid; polys
      obtain ⟨j,hj⟩ := h.evenTie hx (Or.inl eq)
      rw [hk] at hj
      have := Int.eq_of_mul_eq_mul_right (show z ≠ 0 by omega) hj
      omega
    · rw [hm]
      exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hz)
  · exact hd

private theorem winner_r (h : Basic n z (n+2) x a r b)
    (hx : x < 2*n*n) (he : x=n*n+6*n) (ha : a = (n-6)*z) :
    r = (3*n-8)*z := by
  have hz := h.den
  have hn := h.min
  have hm := h.mesh
  have ht : (x-(n+2)*(n+2))*z+a = (3*n-10)*z := by rw [he,ha]; polys
  obtain ⟨k,hk⟩ := h.rGrid hx (by
    rw [ht]; intro v
    have := Int.le_of_mul_le_mul_right v.2 hz
    omega)
  have hb := h.smallE hx
  unfold Within at hb
  rw [ht,hk,← Int.sub_mul,← Int.neg_mul] at hb
  have hi := Int.le_of_mul_le_mul_right hb.1 hz
  have hu := Int.le_of_mul_le_mul_right hb.2 hz
  by_cases e : 4*k = 3*n-12
  · have eq : r-((x-(n+2)*(n+2))*z+a) = -(2*z) := by
      rw [ht,hk,← Int.sub_mul,show 4*k-(3*n-10) = -2 by omega,Int.neg_mul]
    obtain ⟨j,hj⟩ := h.evenTie hx (Or.inr eq)
    rw [hk] at hj
    have := Int.eq_of_mul_eq_mul_right (show z ≠ 0 by omega) hj
    omega
  · rw [hk,show 4*k = 3*n-8 by omega]

-- The strict midpoint comparison checked by cell determines b uniquely.
private theorem correction {k : Int} (h : Basic n z s x a r b)
    (hz : Dyadic z) (hb : Round n (n*r) (2*s) b)
    (hr : ¬ Within r (2*s*z)) (hk : r = 4*k*z)
    (hidx : -2*s < 4*s*idx n s k-4*n*k ∧ 4*s*idx n s k-4*n*k < 2*s) :
    b = 2*idx n s k*z := by
  have hn := h.min
  have hs := h.roots.1
  have hp := h.den
  have hn' : 0 < n := by omega
  have ht : n*(2*z)*(2*s) < 2*(↑(n*r).natAbs : Int) := by
    rw [show n*(2*z)*(2*s) = 2*(n*(2*s*z)) by ac_rfl]
    by_cases e : 2*s*z < r
    · have := Int.mul_lt_mul_of_pos_left e hn'
      omega
    · have h0 : r < -(2*s*z) := by unfold Within at hr; omega
      have := Int.mul_lt_mul_of_pos_left h0 hn'
      rw [Int.mul_neg] at this
      omega
  obtain ⟨j,hj⟩ := on_grid hn' (by omega) (twice hz) hb ht
  have e : 2*s*b-n*r = (4*s*j-4*n*k)*z := by rw [hj,hk]; polys
  have hv := h.divErr
  unfold Within at hv
  rw [e,← Int.neg_mul] at hv
  have hl := Int.le_of_mul_le_mul_right hv.1 hp
  have hu := Int.le_of_mul_le_mul_right hv.2 hp
  have eq : j = idx n s k := by
    by_cases e1 : j < idx n s k
    · have := Int.mul_le_mul_of_nonneg_left (show j+1 ≤ idx n s k by omega)
        (show 0 ≤ 4*s by omega)
      rw [Int.mul_add] at this
      omega
    by_cases e2 : idx n s k < j
    · have := Int.mul_le_mul_of_nonneg_left (show idx n s k+1 ≤ j by omega)
        (show 0 ≤ 4*s by omega)
      rw [Int.mul_add] at this
      omega
    omega
  rw [hj,eq]
  ac_rfl

-- Lift one checked endpoint to every rational low in its cell.
private theorem lift_cell {A B X d c : Int}
    (hB : 0 < B) (hz : 0 < z)
    (hd : d*z ≤ a) (hc : X = c*z)
    (hv : A*(c*c) ≤ B*(x+d)) :
    A*(X*X) ≤ B*((x*z+a)*z) ∧
    (A*(X*X) = B*((x*z+a)*z) ↔ A*(c*c) = B*(x+d) ∧ d*z=a) := by
  have h1 := Int.mul_le_mul_of_nonneg_right hv (Int.le_of_lt (Int.mul_pos hz hz))
  have h2 := Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt (Int.mul_pos hB hz))
  subst X
  constructor
  · polys
  · constructor
    · intro he
      have e : d*z = a := by
        by_cases e : d*z < a
        · have := Int.mul_lt_mul_of_pos_left e (Int.mul_pos hB hz)
          polys
        · omega
      exact ⟨Int.eq_of_mul_eq_mul_right (Int.ne_of_gt (Int.mul_pos hz hz)) (by polys), e⟩
    · rintro ⟨eq,ea⟩
      have := congrArg (fun y : Int => y*(z*z)) eq
      dsimp at this
      rw [← ea]
      polys

def Wins (n x a z s b : Int) :=
    let Z := s*n*z+b
    4*D n*(Z*Z) ≤ U n*U n*((x*z+a)*z) ∧
    (4*D n*(Z*Z) = U n*U n*((x*z+a)*z) ↔ x=n*n+6*n ∧ a=(n-6)*z)

private theorem coarse (h : Basic n z s x a r b) (hz : Dyadic z)
    (hr : Round n ((x-s*s)*z+a) 1 r) (hb : Round n (n*r) (2*s) b)
    (hx : x < 2*n*n) (hr' : ¬ Within r (2*s*z))
    (hw : Within r ((span n x s+2)*z)) (hs : span n x s+2 ≤ 4*n)
    (hwinner : x=n*n+6*n → s=n+2)
    (hc : ∀ k : Int, -n ≤ k → k ≤ n → cell n x s k = true) :
    Wins n x a z s b := by
  have hn := h.min
  have hp := h.den
  have hg := h.roots.1
  have ht : ¬ Within ((x-s*s)*z+a) (2*n*z) := by
    intro h0
    have h1 := boundary (n:=n) (by omega) (twice hz) hr (by
      obtain ⟨_,_⟩ := h0; constructor <;> polys)
    have := Int.mul_le_mul_of_nonneg_right hg (Int.le_of_lt hp)
    apply hr'
    obtain ⟨_,_⟩ := h1
    constructor <;> polys
  obtain ⟨k,hk⟩ := h.rGrid hx ht
  have hk' : 4*k ≤ span n x s+2 ∧ -(span n x s+2) ≤ 4*k := by
    unfold Within at hw
    rw [hk,← Int.neg_mul] at hw
    exact ⟨Int.le_of_mul_le_mul_right hw.2 hp,Int.le_of_mul_le_mul_right hw.1 hp⟩
  have hidx : 4*k < -2*s ∨ 2*s < 4*k := by
    by_cases h1 : 4*k < -2*s ∨ 2*s < 4*k
    · exact h1
    exfalso
    apply hr'
    have := Int.mul_le_mul_of_nonneg_right (show -2*s ≤ 4*k by omega) (Int.le_of_lt hp)
    have := Int.mul_le_mul_of_nonneg_right (show 4*k ≤ 2*s by omega) (Int.le_of_lt hp)
    rw [hk]; constructor <;> polys
  have test := hc k (by omega) (by omega)
  simp only [cell,decide_eq_true_eq] at test
  obtain ⟨t1,t2,t3⟩ := test hidx hk'
  have hb' := correction h hz hb hr' hk ⟨t1,t2⟩
  have hd := above_midpoint h hx hk
  have ha := h.low hx
  unfold Within at ha
  have hd' : least n x s k*z ≤ a := by
    unfold least
    by_cases e : -n ≤ adjusted n x s k
    · rw [Int.max_eq_right e]; exact hd
    rw [Int.max_eq_left (by omega),Int.neg_mul]
    exact ha.1
  have hl := Int.le_of_mul_le_mul_right (show least n x s k*z ≤ n*z by omega) hp
  obtain ⟨hv,he,hm⟩ := t3 hl
  have hu : 0 < U n := by
    have := Int.mul_pos (show 0 < n by omega) (show 0 < n by omega)
    unfold U
    polys
  obtain ⟨hu',hi⟩ := lift_cell (Int.mul_pos hu hu) hp hd'
    (show s*n*z+b = (s*n+2*idx n s k)*z by rw [hb',Int.add_mul]) hv
  refine ⟨hu',hi.trans ?_⟩
  rw [he]
  constructor
  · rintro ⟨⟨e,f⟩,g⟩
    exact ⟨e,by rw [f] at g; exact g.symm⟩
  · rintro ⟨e,f⟩
    have hw' : r = (3*n-8)*z := by
      have eq := hwinner e
      subst s
      exact winner_r h hx e f
    have hv' := Int.eq_of_mul_eq_mul_right (show z ≠ 0 by omega) (hk.symm.trans hw')
    have hf := hm e hv'
    exact ⟨⟨e,hf⟩,by rw [hf,f]⟩

private theorem strict (h : 4*D n*numerator n z ((x-s*s)*z+a) s b < C n*((x*z+a)*z))
    (hx : ¬ (x=n*n+6*n ∧ a=(n-6)*z)) :
    Wins n x a z s b := by
  have eq : U n*U n = 4*D n*(n*n)+C n := by unfold U D C; polys
  rw [← squared_identity,Int.mul_sub] at h
  unfold Wins
  dsimp
  rw [eq,Int.add_mul (4*D n*(n*n)),Int.mul_assoc (4*D n)]
  exact ⟨by omega,fun e => by omega,fun e => False.elim (hx e)⟩

private theorem optimize (h : Basic n z s x a r b) (hz : Dyadic z)
    (hr : Round n ((x-s*s)*z+a) 1 r) (hb : Round n (n*r) (2*s) b)
    (edge : x = 2*n*n → -(n*z) ≤ a)
    (hrow : row n x s = true) (hcells : simple n x s = true ∨
      ∀ k : Int, -n ≤ k → k ≤ n → cell n x s k = true) :
    0 < x*z+a ∧
    -(4*n*n-4)*((x*z+a)*z) < n*n*numerator n z ((x-s*s)*z+a) s b ∧
    Wins n x a z s b := by
  have hn := h.min
  have hn' : 0 < n := by omega
  have hp := h.den
  have hs := h.roots.1
  obtain ⟨hl,ht⟩ := ranges h edge
  obtain ⟨he,hw,hv,hq⟩ := round_bounds h hz hr ht
  simp only [row,decide_eq_true_eq] at hrow
  obtain ⟨_,_,_,_,hy,hc,hd,hf,hu⟩ := hrow
  have ht' := Int.mul_pos hy hp
  have hd' : 0 < 4*D n := by omega
  refine ⟨by omega,floorBound hn hp hl hv.1 hf b,?_⟩
  by_cases e : simple n x s = true
  · simp only [simple,decide_eq_true_eq] at e
    exact strict (box hn' hp (show 0 < 2*s by omega) hc hd' e.1 hl hv.2 hq)
      (fun w => e.2 w.1)
  obtain ⟨hx,he',hw',hwin,cut⟩ := hu.resolve_left e
  rw [he'] at he hw
  by_cases hh : Within r (2*s*z)
  · obtain ⟨u,v⟩ := tight h hz hb hh he
    have cut' : 4*D n*(n*(2*n+s)*(1*1)+(n+1)*(n+1)) < C n*(x-left n x)*(1*1) := by
      simpa using cut
    apply strict (box hn' hp (w:=1) (by decide) hc hd' cut' hl u (by simpa using v))
    rintro ⟨h1,h2⟩
    have hw0 : r = (3*n-8)*z := by
      have := hwin h1
      subst s
      exact winner_r h hx h1 h2
    have hw1 := hh.2
    rw [hw0,hwin h1] at hw1
    have := Int.le_of_mul_le_mul_right hw1 hp
    omega
  exact coarse h hz hr hb hx hh hw hw' hwin (hcells.resolve_left e)

-- Lower ratio bound (1−2g)². The winner exceeds (1+2g)².
-- The extra restrictions i and edge are exactly the two normalizing
-- binade conventions needed in this calculation.
theorem normalized_small {i : Nat} {e H d L : Int}
    (hn : n=32 ∨ n=64) (hi : (i:Int) < n) (hx : x = high n i)
    (edge : x = 2*n*n → -(n*z) ≤ a)
    (h : Input n z s x a)
    (he : Round n ((x-s*s)*z) 1 e)
    (hr : Round n (e+a) 1 r) (hb : Round n (n*r) (2*s) b)
    (hh : Round n (s*n*z+b) 1 H) (hd : Round n (H-s*n*z) 1 d)
    (hl : Round n (b-d) 1 L) :
    let Z := H+L
    let X := x*z+a
    0 < Z ∧ 0 < X ∧
    (n*n-2)*(n*n-2)*(X*z) < n*n*(Z*Z) ∧
    4*D n*((n*n+2)*(n*n+2)) < n*n*(U n*U n) ∧
    4*D n*(Z*Z) ≤ U n*U n*(X*z) ∧
    (4*D n*(Z*Z) = U n*U n*(X*z) ↔ x = n*n+6*n ∧ a = (n-6)*z) := by
  have hp : Dyadic n := by
    rcases hn with e|e
    · exact ⟨5,e⟩
    · exact ⟨6,e⟩
  have hmin := h.min
  obtain ⟨j,h1,h2,h3⟩ := exact_residual h
  have hw := twice (twice h.den)
  have hz : (x-s*s)*z = j*(2*(2*z)) := by rw [h3]; polys
  have ee := exact_on (by omega) hw he (by
    have hh := pos_pow hw
    have := Int.mul_lt_mul_of_pos_right h1 hh
    have := Int.mul_lt_mul_of_pos_right h2 hh
    rw [hz]
    constructor <;> polys) ⟨j,hz⟩
  rw [ee] at hr
  have ht := derive h hr hb
  obtain ⟨u,v⟩ := table hn hi hx ⟨h.range.1,h.range.2.2⟩ h.cell
  obtain ⟨hX,hf,hu⟩ := optimize ht h.den hr hb edge u v
  dsimp
  rw [fast hp h.den ht hb hh hd hl]
  rw [← squared_identity] at hf
  refine ⟨positive_output ht,hX,?_,?_,hu⟩
  · generalize (s*n*z+b) = Z at *
    generalize ((x*z+a)*z) = Y at *
    polys
  · rcases hn with rfl|rfl <;> decide +kernel

-- The five-bit winner, including RN(x+a) = x.
theorem small_example :
    (32:Int) = 2^5 ∧ (3:Int) < 32 ∧ 1216 = high 32 3 ∧
    ((1216:Int) = 2*32*32 → -(32*1) ≤ (26:Int)) ∧
    Input 32 1 34 1216 26 ∧ Round 32 (1216+26) 1 1216 ∧
    Round 32 ((1216-34*34)*1) 1 60 ∧ Round 32 (60+26) 1 88 ∧
    Round 32 (32*88) (2*34) 42 ∧ Round 32 (34*32*1+42) 1 1152 ∧
    Round 32 (1152-34*32*1) 1 64 ∧ Round 32 (42-64) 1 (-22) := by
  refine ⟨by decide,by decide,by decide,by decide,
    ⟨by decide,by decide,⟨0,rfl⟩,by decide,by decide,by decide,by decide,
    by constructor <;> decide,fun _ => ⟨3,by decide⟩,fun _ => by constructor <;> decide,
    Or.inr ⟨1,26,⟨0,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩⟩,
    Or.inr ⟨64,19,⟨6,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨2,30,⟨1,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨4,22,⟨2,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨2,21,⟨1,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨64,18,⟨6,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨2,32,⟨1,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨1,-22,⟨0,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩⟩


end Square.Endpoints
#print axioms Square.Endpoints.rows32
#print axioms Square.Endpoints.rows64
#print axioms Square.Endpoints.table
#print axioms Square.Endpoints.normalized_small
#print axioms Square.Endpoints.small_example
