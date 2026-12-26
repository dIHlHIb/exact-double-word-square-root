import Std

/-! A squared-error route to Sections 3–4. In units g=1/N² write
x for the high word, S for s/u and X,z for the numerator and denominator
of the total. Then t=X-S²z and b is the numerator of the correction.
For Z=s+b/(N²z) and the physical input X/(N²z),

   W = (Z²/(X/(N²z)) - 1)/g = (N z (2 S b - N t) + b²)/(X z).

This eliminates the exact root and keeps even extremely small lows. -/
namespace Square
-- Distribute integer products and sort factors before linear arithmetic.
local macro "polys" : tactic => `(tactic| (
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

def D (n : Int) := n*n+7*n-6
def C (n : Int) := 25*n*n-168*n+144
def numerator (n z t s b : Int) := n*z*(2*s*b-n*t)+b*b

-- The winning W is C/(4D).
def Below (n z X t s b : Int) :=
  4*D n*numerator n z t s b < C n*(X*z)

variable {n s x z a t r b X B M L : Int}

private theorem sizes (h : 128 ≤ n) :
    0 < D n ∧ 22*D n < C n ∧ C n < 25*D n := by
  have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ n by omega)
  unfold C D
  exact ⟨by polys,by polys,by polys⟩

private theorem powers (h : 128 ≤ n) :
    128*n ≤ n*n ∧ 128*n*n ≤ n*n*n ∧ 128*n*n*n ≤ n*n*n*n := by
  have hn : 0 ≤ n := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right h hn
  have h2 := Int.mul_le_mul_of_nonneg_right h1 hn
  exact ⟨h1,h2,Int.mul_le_mul_of_nonneg_right h2 hn⟩

-- Bounds on 4X, 4(2Sb-Nt), 4|b| after removing the common
-- denominator. Splitting the parameters keeps the checks small.
def Cut (n M L B : Int) := D n*(4*n*L+B*B) < C n*M

private theorem largeCut (hn : 128 ≤ n) :
    Cut n (8*n*n-8*n) (32*n) (7*n+8) := by
  obtain ⟨_,_,_⟩ := powers hn
  unfold Cut D C
  polys

private theorem exactCut (hn : 128 ≤ n) :
    Cut n (4*n*n-4*n) (8*n) (6*n+12) := by
  obtain ⟨_,_,_⟩ := powers hn
  unfold Cut D C
  polys

private theorem farCut (hn : 128 ≤ n) :
    Cut n (4*n*n+68*n+324) (16*n+80) (6*n-4) := by
  obtain ⟨_,_,_⟩ := powers hn
  unfold Cut D C
  polys

private theorem tinyCut (hn : 128 ≤ n) :
    Cut n (4*n*n+6*n) (16*n+16) (5*n+8) := by
  obtain ⟨_,_,_⟩ := powers hn
  unfold Cut D C
  polys

private theorem errorCut (hn : 128 ≤ n) :
    Cut n (4*n*n+4*n) (12*n+16) (6*n+8) := by
  obtain ⟨_,_,_⟩ := powers hn
  unfold Cut D C
  polys

private theorem tieCut (hn : 128 ≤ n) :
    Cut n (4*n*n+42*n) (16*n+32) (6*n-48) := by
  obtain ⟨_,_,_⟩ := powers hn
  unfold Cut D C
  polys

private theorem grow {d : Int} (hn : 128 ≤ n) (h : Cut n M L B) (hd : 0 ≤ d) :
    Cut n (M+8*n*d) (L+8*d) B := by
  obtain ⟨hp,hc,_⟩ := sizes hn
  have ht := Int.mul_le_mul_of_nonneg_right (show 4*D n ≤ C n by omega)
    (Int.mul_nonneg (show 0 ≤ n by omega) hd)
  unfold Cut at *
  rw [Int.mul_add (C n),Int.mul_add (4*n), Int.add_right_comm (4*n*L),Int.mul_add (D n)]
  have he : D n*(4*n*(8*d)) ≤ C n*(8*n*d) := by unfold C D at *; polys
  omega

private theorem square_bound {u v : Int} (h : -v ≤ u ∧ u ≤ v) : u*u ≤ v*v := by
  have := Int.mul_nonneg (show 0 ≤ v-u by omega) (show 0 ≤ v+u by omega)
  polys

private theorem envelope (hn : 128 ≤ n) (hz : 0 < z) (h : Cut n M L B)
    (hx : M*z ≤ 4*X) (hp : 4*(2*s*b-n*t) ≤ L*z)
    (hb : -(B*z) ≤ 4*b ∧ 4*b ≤ B*z) : Below n z X t s b := by
  obtain ⟨hd,hc,_⟩ := sizes hn
  have h1 := square_bound hb
  have h2 := Int.mul_le_mul_of_nonneg_left hp
    (Int.mul_nonneg (show 0 ≤ n by omega) (Int.le_of_lt hz))
  have h3 : 16*numerator n z t s b ≤ (4*n*L+B*B)*(z*z) := by
    unfold numerator; polys
  have ht := Int.mul_le_mul_of_nonneg_left h3 (Int.le_of_lt hd)
  have hu := Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt hz)
  have hv := Int.mul_le_mul_of_nonneg_left hu (show 0 ≤ C n by omega)
  unfold Cut at h
  have hw := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hz hz)
  unfold Below
  rw [Int.mul_left_comm (D n) 16, ← Int.mul_assoc (D n)] at ht
  rw [Int.mul_assoc M,Int.mul_assoc 4] at hv
  rw [← Int.mul_assoc (C n) M, Int.mul_left_comm (C n) 4] at hv
  rw [Int.mul_assoc 4]
  omega

-- Both signs of each rounding are bounded. A band is closed.
def Within (x d : Int) := -d ≤ x ∧ x ≤ d

private theorem bcap {J : Int} (hn : 128 ≤ n) (hz : 0 < z) (hs : n ≤ s)
    (hr : Within (2*r) (J*z)) (hb : Within (2*s*b-n*r) (2*s*z))
    (cut : 2*n*J+8*s ≤ 2*s*B) : -(B*z) ≤ 4*b ∧ 4*b ≤ B*z := by
  obtain ⟨hl,hu⟩ := hr
  obtain ⟨h1,h2⟩ := hb
  have hn' : 0 ≤ n := by omega
  have hs' : 0 < 2*s := by omega
  have := Int.mul_le_mul_of_nonneg_left hl hn'
  have := Int.mul_le_mul_of_nonneg_left hu hn'
  have := Int.mul_le_mul_of_nonneg_right cut (Int.le_of_lt hz)
  constructor <;> apply Int.le_of_mul_le_mul_left _ hs' <;> polys


-- Here x is an integral multiple of g. Signed low words and both
-- corrections use a common positive denominator z. These are necessary
-- conditions from the rounding cells, not a sufficiency test for floats.
structure Basic (n z s x a r b : Int) : Prop where
  min : 32 ≤ n
  mesh : n%8 = 0
  den : 0 < z
  high : n*n ≤ x ∧ x < 4*n*n
  roots : n ≤ s ∧ s ≤ 2*n ∧ s%2 = 0
  cell : (s-1)*(s-1) < x ∧ x < (s+1)*(s+1)
  total : Within a (2*n*z)
  bigE : Within (r-((x-s*s)*z+a)) (4*z)
  divErr : Within (2*s*b-n*r) (2*s*z)
  exactDiv : s = n → 2*b = r
  -- On the lower binade the high word uses spacing 2u.
  highGrid : x < 2*n*n → ∃ j : Int, x = n*n+2*n*j
  low : x < 2*n*n → Within a (n*z)
  smallE : x < 2*n*n → Within (r-((x-s*s)*z+a)) (2*z)
  -- A magnitude above u/2 forces a low on the g grid.
  lowGrid : x < 2*n*n → ¬ Within (2*a) (n*z) → ∃ m : Int, a = m*z
  -- An error larger than g requires mesh 4g. At a half step the
  -- selected significand must be even. Above u the b grid is 2g.
  coarse : x < 2*n*n → z < r-((x-s*s)*z+a) →
    ¬ Within ((x-s*s)*z+a) (2*n*z)
  rGrid : x < 2*n*n → ¬ Within ((x-s*s)*z+a) (2*n*z) → ∃ j : Int, r = 4*j*z
  evenTie : x < 2*n*n → (r-((x-s*s)*z+a) = 2*z ∨ r-((x-s*s)*z+a) = -(2*z)) →
    ∃ j : Int, r = 8*j*z
  bGrid : 2*s*z < r → ∃ j : Int, b = 2*j*z

structure Trace (n z s x a r b : Int) : Prop extends Basic n z s x a r b where
  size : 128 ≤ n

def Small (n z s x a b : Int) :=
  Below n z (x*z+a) ((x-s*s)*z+a) s b

private theorem pcost {E : Int} (hn : 128 ≤ n) (hr : r-t ≤ E*z)
    (hb : Within (2*s*b-n*r) (2*s*z)) :
    4*(2*s*b-n*t) ≤ (8*s+4*n*E)*z := by
  have := Int.mul_le_mul_of_nonneg_left hr (show 0 ≤ n by omega)
  have := hb.2
  polys

private theorem rcap {E F : Int} (hc : (s-1)*(s-1) < x ∧ x < (s+1)*(s+1))
    (hz : 0 < z) (ha : Within (2*a) (F*z)) (he : Within (r-((x-s*s)*z+a)) (E*z)) :
    Within (2*r) ((4*s+2+F+2*E)*z) := by
  obtain ⟨hl,hu⟩ := he
  obtain ⟨al,au⟩ := ha
  have := Int.mul_lt_mul_of_pos_right hc.1 hz
  have := Int.mul_lt_mul_of_pos_right hc.2 hz
  constructor <;> polys

private theorem large (h : Trace n z s x a r b) (hx : 2*n*n ≤ x) :
    Small n z s x a b := by
  have hn := h.size
  have hz := h.den
  obtain ⟨hs,hu,_⟩ := h.roots
  obtain ⟨al,au⟩ := h.total
  have hr := rcap (F:=4*n) h.cell hz (by constructor <;> polys) h.bigE
  have hc : 7*n ≤ 5*s := by
    by_cases e : 5*s < 7*n
    · have ht := Int.mul_self_lt_mul_self (show 0 ≤ 5*s by omega) e
      have hw := Int.mul_le_mul_of_nonneg_right (show 5*s ≤ 7*n by omega) (show 0 ≤ n by omega)
      have := h.cell.2
      obtain ⟨_,_,_⟩ := powers hn
      polys
    · omega
  apply envelope hn hz (largeCut hn)
  · have := Int.mul_le_mul_of_nonneg_right hx (Int.le_of_lt hz)
    polys
  · have := pcost hn h.bigE.2 h.divErr
    have := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt hz)
    polys
  · apply bcap hn hz hs hr h.divErr
    have := Int.mul_le_mul_of_nonneg_left hc (show 0 ≤ n by omega)
    obtain ⟨_,_,_⟩ := powers hn
    polys

private theorem first (h : Trace n z s x a r b) (hx : x < 2*n*n) (e : s = n) :
    Small n z s x a b := by
  subst s
  have hn := h.size
  have hz := h.den
  obtain ⟨al,au⟩ := h.low hx
  have hr := rcap (F:=2*n) h.cell hz (by constructor <;> polys) (h.smallE hx)
  apply envelope hn hz (exactCut hn)
  · have := Int.mul_le_mul_of_nonneg_right h.high.1 (Int.le_of_lt hz)
    polys
  · have hd := Int.mul_le_mul_of_nonneg_left (h.smallE hx).2 (show 0 ≤ n by omega)
    have he := h.exactDiv rfl
    rw [← he] at hd
    polys
  · apply bcap hn hz (Int.le_refl _) hr h.divErr
    polys

private theorem far (h : Trace n z s x a r b) (hx : x < 2*n*n) (hs : n+10 ≤ s) :
    Small n z s x a b := by
  have hn := h.size
  have hz := h.den
  obtain ⟨al,au⟩ := h.low hx
  have hr := rcap (F:=2*n) h.cell hz (by constructor <;> polys) (h.smallE hx)
  have hg := grow hn (farCut hn) (show 0 ≤ s-n-10 by omega)
  apply envelope hn hz hg
  · have hi := h.cell.1
    have ht := Int.mul_nonneg (show 0 ≤ s-n-10 by omega) (show 0 ≤ s-n+8 by omega)
    have hu : n*n+17*n+81+2*n*(s-n-10) ≤ x-n := by polys
    have := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt hz)
    polys
  · have := pcost hn (h.smallE hx).2 h.divErr
    polys
  · apply bcap hn hz h.roots.1 hr h.divErr
    have := Int.mul_le_mul_of_nonneg_left hs (show 0 ≤ n by omega)
    have := Int.mul_le_mul_of_nonneg_left hs (show 0 ≤ n-4 by omega)
    polys

private theorem near (h : Trace n z s x a r b) (hx : x < 2*n*n) (hs : n+2 ≤ s) :
    ¬ Small n z s x a b →
    ¬ Within (2*a) (n*z) ∧ z < r-((x-s*s)*z+a) := by
  intro bad
  have hn := h.size
  have hz := h.den
  obtain ⟨al,au⟩ := h.low hx
  have hi := h.cell.1
  have ht := Int.mul_nonneg (show 0 ≤ s-n-2 by omega) (show 0 ≤ s-n by omega)
  have hu : n*n+2*n+2*n*(s-n-2) ≤ x := by polys
  have hw := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt hz)
  have hv := Int.mul_le_mul_of_nonneg_left hs (show 0 ≤ n by omega)
  constructor
  · intro ha
    apply bad
    have hr := rcap h.cell hz ha (h.smallE hx)
    have hg := grow hn (tinyCut hn) (show 0 ≤ s-n-2 by omega)
    apply envelope hn hz hg
    · have := ha.1
      polys
    · have := pcost hn (h.smallE hx).2 h.divErr
      polys
    · apply bcap hn hz h.roots.1 hr h.divErr
      polys
  · by_cases he : r-((x-s*s)*z+a) ≤ z
    · exfalso
      apply bad
      have hr := rcap (F:=2*n) h.cell hz (by constructor <;> polys) (h.smallE hx)
      have hg := grow hn (errorCut hn) (show 0 ≤ s-n-2 by omega)
      apply envelope hn hz hg
      · polys
      · have := pcost (E:=1) hn (by omega : r-((x-s*s)*z+a) ≤ 1*z) h.divErr
        polys
      · apply bcap hn hz h.roots.1 hr h.divErr
        polys
    · omega

-- With a on the g grid and r on the 4g grid the only remaining
-- possibility is the upward half step, so r is even on that grid.
private theorem tie (h : Trace n z s x a r b) (hx : x < 2*n*n)
    (hs : n+2 ≤ s) (bad : ¬ Small n z s x a b) :
    ∃ m j : Int, a = m*z ∧ r = 8*j*z ∧ 8*j = x-s*s+m+2 ∧
    -n ≤ m ∧ m ≤ n ∧ ¬ Within (2*m) n ∧ ¬ Within (x-s*s+m) (2*n) := by
  obtain ⟨ha,he⟩ := near h hx hs bad
  obtain ⟨m,hm⟩ := h.lowGrid hx ha
  have ht := h.coarse hx he
  obtain ⟨l,hl⟩ := h.rGrid hx ht
  have hz := h.den
  have hu := (h.smallE hx).2
  have ht' : r-((x-s*s)*z+a) = (4*l-(x-s*s+m))*z := by rw [hm,hl,Int.sub_mul (4*l),Int.add_mul]
  rw [ht'] at he hu
  have hi := Int.le_of_mul_le_mul_right hu hz
  have hd := Int.lt_of_mul_lt_mul_right
    (show 1*z < (4*l-(x-s*s+m))*z by omega) (Int.le_of_lt hz)
  have he' : r-((x-s*s)*z+a) = 2*z := by
    rw [ht',show 4*l-(x-s*s+m) = 2 by omega]
  obtain ⟨j,hj⟩ := h.evenTie hx (Or.inl he')
  have eq := Int.eq_of_mul_eq_mul_right (show z ≠ 0 by omega)
    (show (8*j)*z = (x-s*s+m+2)*z by rw [← hj,Int.add_mul,Int.add_mul,← hm]; omega)
  obtain ⟨h0,h1⟩ := h.low hx
  rw [hm] at h0 h1 ha ht
  refine ⟨m,j,hm,hj,eq,Int.le_of_mul_le_mul_right ?_ hz,Int.le_of_mul_le_mul_right h1 hz,?_,?_⟩
  · rw [Int.neg_mul]; exact h0
  · rintro ⟨v,w⟩
    have := Int.mul_le_mul_of_nonneg_right v (Int.le_of_lt hz)
    have := Int.mul_le_mul_of_nonneg_right w (Int.le_of_lt hz)
    apply ha
    constructor <;> polys
  · rintro ⟨v,w⟩
    have := Int.mul_le_mul_of_nonneg_right v (Int.le_of_lt hz)
    have := Int.mul_le_mul_of_nonneg_right w (Int.le_of_lt hz)
    apply ht
    constructor <;> polys


private theorem discrete (h : Trace n z s x a r b) (hx : x < 2*n*n)
    (hs : n+2 ≤ s) (hs' : s < n+10) (bad : ¬ Small n z s x a b) :
    ∃ m : Int, a = m*z ∧ x = n*n+2*n*(s-n+1) ∧
      r = (2*n-(s-n)*(s-n)+m+2)*z ∧ n < 2*m ∧ m ≤ n-2 ∧
      (s = n+2 → (m-2)%8 = 0) := by
  have hn := h.size
  have he := h.mesh
  have ht := h.roots.2.2
  obtain ⟨m,j,hm,hr,eq,hl,hu,ha,hv⟩ := tie h hx hs bad
  obtain ⟨k,hk⟩ := h.highGrid hx
  obtain ⟨u,v⟩ := h.cell
  have hsq : 4 ≤ (s-n)*(s-n) ∧ (s-n)*(s-n) ≤ 64 :=
    ⟨Int.mul_self_le_mul_self (a:=2) (by decide) (by omega),
      Int.mul_self_le_mul_self (b:=8) (by omega) (by omega)⟩
  have h0 : n*n+2*n*(s-n-1) < x := by
    have := Int.mul_nonneg (show 0 ≤ s-n-1 by omega) (show 0 ≤ s-n-1 by omega)
    polys
  have h1 : x < n*n+2*n*(s-n+2) := by
    have := Int.mul_self_le_mul_self (show 0 ≤ s-n+1 by omega) (show s-n+1 ≤ 9 by omega)
    polys
  have kk : s-n ≤ k ∧ k ≤ s-n+1 := by
    rw [hk] at h0 h1
    have h2 := Int.lt_of_mul_lt_mul_left (Int.lt_of_add_lt_add_left h0)
      (show 0 ≤ 2*n by omega)
    have h3 := Int.lt_of_mul_lt_mul_left (Int.lt_of_add_lt_add_left h1)
      (show 0 ≤ 2*n by omega)
    omega
  have ke : k = s-n+1 := by
    by_cases e : k = s-n
    · rw [e] at hk
      have h2 : x-s*s = -((s-n)*(s-n)) := by polys
      exfalso
      apply hv
      constructor <;> omega
    · omega
  rw [ke] at hk
  have h2 : x-s*s = 2*n-(s-n)*(s-n) := by polys
  rw [h2] at eq hv
  have h3 : n < 2*m := by unfold Within at ha hv; omega
  have hz : (s-n)*(s-n) % 4 = 0 := by
    rw [Int.mul_emod]
    have : (s-n)%4 = 0 ∨ (s-n)%4 = 2 := by omega
    rcases this with t|t <;> rw [t] <;> decide
  have h4 : m ≤ n-2 := by omega
  refine ⟨m,hm,hk,by rw [hr,eq],h3,h4,?_⟩
  intro h5
  rw [show s-n = 2 by omega] at eq
  omega

private theorem later (h : Trace n z s x a r b) (hx : x < 2*n*n)
    (hs : n+4 ≤ s) (hs' : s < n+10) (bad : ¬ Small n z s x a b) : False := by
  obtain ⟨m,hm,he,hr,ml,mu,_⟩ := discrete h hx (by omega) hs' bad
  have hn := h.size
  have hz := h.den
  have hs2 := Int.mul_self_le_mul_self (a:=4) (b:=s-n) (by decide) (by omega)
  have hs3 := Int.mul_self_le_mul_self (a:=s-n) (b:=8) (by omega)
    (by have := h.roots.2.2; have := h.mesh; omega)
  have h1 := Int.mul_le_mul_of_nonneg_right
    (show 2*n-(s-n)*(s-n)+m+2 ≤ 3*n-16 by omega) (Int.le_of_lt hz)
  have h2 := Int.mul_pos (show 0 < 2*n-(s-n)*(s-n)+m+2 by omega) hz
  have hg := grow hn (tieCut hn) (show 0 ≤ s-n-4 by omega)
  apply bad
  apply envelope hn hz hg
  · have := Int.mul_le_mul_of_nonneg_right (show n ≤ 2*m by omega) (Int.le_of_lt hz)
    rw [he,hm]
    polys
  · have := pcost hn (h.smallE hx).2 h.divErr
    polys
  · have hr' : Within (2*r) ((6*n-32)*z) := by
      rw [hr]
      constructor <;> polys
    apply bcap hn hz h.roots.1 hr' h.divErr
    have := Int.mul_le_mul_of_nonneg_left hs (show 0 ≤ n by omega)
    polys

private theorem finishB {m : Int} (h : Trace n z (n+2) x a r b)
    (hr : r = (2*n-4+m+2)*z) (ml : n < 2*m) (mu : m ≤ n-2)
    (he : (m-2)%8 = 0) : 2*b = (2*n+m-6)*z := by
  have hn := h.size
  have hz := h.den
  have hd := h.mesh
  have hr' : 2*(n+2)*z < r := by
    rw [hr]
    exact Int.mul_lt_mul_of_pos_right (by omega) hz
  obtain ⟨j,hj⟩ := h.bGrid hr'
  let d := 4*j-(2*n+m-6)
  have e : 2*(n+2)*b-n*r = ((n+2)*d+2*m-12)*z := by
    unfold d
    rw [hr,hj]
    polys
  have hv := h.divErr
  unfold Within at hv
  rw [e, ← Int.neg_mul] at hv
  have hu := Int.le_of_mul_le_mul_right hv.2 hz
  have hl := Int.le_of_mul_le_mul_right hv.1 hz
  have hmod : d%4 = 0 := by unfold d; omega
  have hd' : d = 0 := by
    by_cases h1 : d < 0
    · have := Int.mul_le_mul_of_nonneg_left (show d ≤ -4 by omega) (show 0 ≤ n+2 by omega)
      omega
    · by_cases h2 : 0 < d
      · have := Int.mul_le_mul_of_nonneg_left (show 4 ≤ d by omega) (show 0 ≤ n+2 by omega)
        omega
      · omega
  unfold d at hd'
  rw [hj,← Int.mul_assoc,← Int.mul_assoc,show 2*2*j = 2*n+m-6 by omega]

private theorem lastCompare {v : Int} (hn : 128 ≤ n) (hz : 0 < z)
    (hv : 0 < v) (hu : v ≤ n) (hx : x = n*n+6*n)
    (ha : a = (n-6-v)*z) (hb : 2*b = (3*n-12-v)*z) :
    Small n z (n+2) x a b := by
  have h1 : x*z+a = (D n-v)*z := by unfold D; rw [hx,ha]; polys
  have h2 : 4*numerator n z ((x-(n+2)*(n+2))*z+a) (n+2) b =
      (C n-(14*n-24-v)*v)*(z*z) := by
    have hb1 := congrArg (fun u : Int => u*u) hb
    have hb2 := congrArg (fun u : Int => (n+2)*u*(n*z)) hb
    dsimp at hb1 hb2
    unfold C numerator
    rw [hx,ha]
    polys
  obtain ⟨hd,_,hc⟩ := sizes hn
  have h3 := Int.mul_le_mul_of_nonneg_left (show 25 ≤ 14*n-24-v by omega) (Int.le_of_lt hd)
  have h4 := Int.mul_lt_mul_of_pos_right
    (show C n < D n*(14*n-24-v) by omega) hv
  have h5 : D n*(C n-(14*n-24-v)*v) < C n*(D n-v) := by
    rw [Int.mul_sub,Int.mul_sub (C n),Int.mul_comm (D n) (C n),← Int.mul_assoc]
    omega
  unfold Small Below
  rw [Int.mul_comm 4,Int.mul_assoc,h2,h1,Int.mul_assoc (D n-v),
    ← Int.mul_assoc, ← Int.mul_assoc (C n)]
  exact Int.mul_lt_mul_of_pos_right h5 (Int.mul_pos hz hz)


-- A tie with or improvement on the proposed maximum determines the
-- entire normalized input and the two corrections.
theorem unique_maximum (h : Trace n z s x a r b)
    (hit : C n*((x*z+a)*z) ≤ 4*D n*numerator n z ((x-s*s)*z+a) s b) :
    x = n*n+6*n ∧ a = (n-6)*z ∧ s = n+2 ∧
      r = (3*n-8)*z ∧ 2*b = (3*n-12)*z := by
  have bad : ¬ Small n z s x a b := by unfold Small Below; omega
  have hn := h.size
  have hx : x < 2*n*n := by
    by_cases e : 2*n*n ≤ x
    · exact False.elim (bad (large h e))
    · omega
  have hs := h.roots
  have he := h.mesh
  have h1 : n+2 ≤ s := by
    by_cases e : s = n
    · exact False.elim (bad (first h hx e))
    · omega
  have h2 : s < n+10 := by
    by_cases e : n+10 ≤ s
    · exact False.elim (bad (far h hx e))
    · omega
  have eq : s = n+2 := by
    by_cases e : n+4 ≤ s
    · exact False.elim (later h hx e h2 bad)
    · omega
  subst s
  obtain ⟨m,hm,xm,hr,ml,mu,hmod⟩ := discrete h hx h1 h2 bad
  rw [show n+2-n = 2 by omega] at hr xm
  have hx' : x = n*n+6*n := by polys
  have hb := finishB h hr ml mu (hmod rfl)
  have ha : m = n-6 := by
    have := hmod rfl
    by_cases e : m < n-6
    · exfalso
      apply bad
      apply lastCompare (v:=n-6-m) hn h.den (by omega) (by omega) hx'
      · rw [hm,show n-6-(n-6-m) = m by omega]
      · rw [hb,show 3*n-12-(n-6-m) = 2*n+m-6 by omega]
    · omega
  exact ⟨hx',by rw [hm,ha],rfl,by rw [hr,show 2*n-2*2+m+2 = 3*n-8 by omega],
    by rw [hb,show 2*n+m-6 = 3*n-12 by omega]⟩

theorem squared_identity :
    (s*n*z+b)*(s*n*z+b)-n*n*((x*z+a)*z) =
    numerator n z ((x-s*s)*z+a) s b := by unfold numerator; polys

theorem winner_value (hx : x = n*n+6*n) (ha : a = (n-6)*z)
    (hs : s = n+2) (hb : 2*b = (3*n-12)*z) :
    4*numerator n z ((x-s*s)*z+a) s b = C n*(z*z) ∧ x*z+a = D n*z := by
  have hb1 := congrArg (fun u : Int => u*u) hb
  have hb2 := congrArg (fun u : Int => (n+2)*u*(n*z)) hb
  dsimp at hb1 hb2
  unfold C D numerator
  rw [hx,ha,hs]
  constructor <;> polys

theorem bound_iff (h : Trace n z s x a r b) :
    let F := numerator n z ((x-s*s)*z+a) s b
    4*D n*F ≤ C n*((x*z+a)*z) ∧
    (4*D n*F = C n*((x*z+a)*z) ↔ x = n*n+6*n ∧ a = (n-6)*z) := by
  dsimp
  by_cases hit : C n*((x*z+a)*z) ≤ 4*D n*numerator n z ((x-s*s)*z+a) s b
  · obtain ⟨hx,ha,hs,_,hb⟩ := unique_maximum h hit
    obtain ⟨hp,hd⟩ := winner_value hx ha hs hb
    rw [Int.mul_comm 4,Int.mul_assoc,hp,hd,Int.mul_assoc (D n), Int.mul_left_comm]
    exact ⟨Int.le_refl _,fun _ => ⟨hx,ha⟩,fun _ => rfl⟩
  · refine ⟨by omega,fun _ => by omega,?_⟩
    rintro ⟨hx,ha⟩
    have hn := h.size
    have he := h.mesh
    have hs := h.roots
    obtain ⟨hc,hc'⟩ := h.cell
    have eq : s = n+2 := by
      by_cases e : s = n
      · rw [e] at hc'
        polys
      · by_cases e' : n+4 ≤ s
        · have := Int.mul_self_le_mul_self (show 0 ≤ n+3 by omega)
            (show n+3 ≤ s-1 by omega)
          polys
        · omega
    subst s
    have hz := h.den
    have hsmall : x < 2*n*n := by have := (powers hn).1; polys
    have ht : (x-(n+2)*(n+2))*z+a = (3*n-10)*z := by rw [hx,ha]; polys
    have hb := h.smallE hsmall
    have ht' : ¬ Within ((x-(n+2)*(n+2))*z+a) (2*n*z) := by
      rw [ht]; intro h0
      have := Int.le_of_mul_le_mul_right h0.2 hz
      omega
    obtain ⟨j,hj⟩ := h.rGrid hsmall ht'
    unfold Within at hb
    rw [ht,hj,← Int.sub_mul,← Int.neg_mul] at hb
    have hi := Int.le_of_mul_le_mul_right hb.1 hz
    have hu := Int.le_of_mul_le_mul_right hb.2 hz
    have hp : 4*j = 3*n-8 := by
      by_cases h1 : 4*j = 3*n-12
      · have et : r-((x-(n+2)*(n+2))*z+a) = -(2*z) := by
          rw [ht,hj,← Int.sub_mul,show 4*j-(3*n-10) = -2 by omega,Int.neg_mul]
        obtain ⟨k,hk⟩ := h.evenTie hsmall (Or.inr et)
        rw [hj] at hk
        have := Int.eq_of_mul_eq_mul_right (show z ≠ 0 by omega) hk
        omega
      · omega
    have hr : r = (2*n-4+(n-6)+2)*z := by rw [hj,show 4*j = 2*n-4+(n-6)+2 by omega]
    have hbb := finishB h hr (by omega) (by omega) (by omega)
    rw [show 2*n+(n-6)-6 = 3*n-12 by omega] at hbb
    obtain ⟨hf,hx'⟩ := winner_value hx ha (s:=n+2) rfl hbb
    rw [Int.mul_comm 4,Int.mul_assoc,hf,hx',Int.mul_assoc (D n), Int.mul_left_comm]

-- The underestimate side is separated by the fixed relative error
-- (8/3)g. These inequalities encode both square comparisons.
theorem underestimate (h : Trace n z s x a r b) :
    let X := x*z+a
    let W := numerator n z ((x-s*s)*z+a) s b
    0 < X ∧ -5*(X*z) < W ∧
    (3*n*n-8)*(3*n*n-8) < 9*n*n*(n*n-5) ∧
    4*D n*(48*n*n+64) < 9*n*n*C n := by
  have hn := h.size
  have hz := h.den
  have hs := h.roots.2.1
  have h1 := (powers hn).1
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hz)
  have h3 := Int.mul_le_mul_of_nonneg_right h.high.1 (Int.le_of_lt hz)
  have h4 := h.total.1
  have h5 := Int.mul_pos (show 0 < n by omega) hz
  have hp : 0 < x*z+a := by polys
  have hu : n*(2*s*b-n*((x-s*s)*z+a)) > -5*(x*z+a) := by
    have hd := h.divErr.1
    by_cases e : x < 2*n*n
    · have hi := Int.mul_le_mul_of_nonneg_left (h.smallE e).1 (show 0 ≤ n by omega)
      have hv := h.cell.1
      have ho : 2*s*n+2*n*n < 5*(x-2*n) := by
        have he := h.roots.1
        have := Int.mul_nonneg (show 0 ≤ s-n by omega) (show 0 ≤ 5*s+3*n-10 by omega)
        polys
      have hx := Int.mul_lt_mul_of_pos_right ho hz
      have ht := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ n by omega)
      have hw := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ n by omega)
      polys
    · have hi := Int.mul_le_mul_of_nonneg_left h.bigE.1 (show 0 ≤ n by omega)
      have ho : 2*s*n+4*n*n < 5*(x-2*n) := by
        have := Int.mul_le_mul_of_nonneg_right hs (show 0 ≤ n by omega)
        polys
      have hx := Int.mul_lt_mul_of_pos_right ho hz
      have ht := Int.mul_le_mul_of_nonneg_left hd (show 0 ≤ n by omega)
      have hw := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ n by omega)
      polys
  have hh := Int.mul_lt_mul_of_pos_right hu hz
  have sq : 0 ≤ b*b := by
    by_cases e : 0 ≤ b
    · exact Int.mul_nonneg e e
    · have := Int.mul_nonneg (show 0 ≤ -b by omega) (show 0 ≤ -b by omega)
      polys
  refine ⟨hp,?_,?_,?_⟩
  · unfold numerator; polys
  · polys
  · obtain ⟨_,_,_⟩ := powers hn
    unfold C D
    polys

-- A complete infinite family satisfying the relaxation, with exact
-- input/output numerators. For binary precision use n=8q=2^p.
theorem attained (q : Int) (hq : 16 ≤ q) :
    Trace (8*q) 1 (8*q+2) (8*q*(8*q)+6*(8*q)) (8*q-6) (24*q-8) (12*q-6) := by
  have hh := Int.mul_le_mul_of_nonneg_right hq (show 0 ≤ q by omega)
  refine ⟨?_,by omega⟩
  constructor
  · omega
  · omega
  · decide
  · constructor <;> polys
  · omega
  · constructor <;> polys
  · constructor <;> omega
  · constructor <;> polys
  · constructor <;> polys
  · omega
  · intro _
    exact ⟨3,by polys⟩
  · intro _
    constructor <;> omega
  · intro _
    constructor <;> polys
  · intro _ _
    exact ⟨8*q-6,by omega⟩
  · intro _ _ hw
    have := hw.2
    polys
  · intro _ _
    exact ⟨6*q-2,by omega⟩
  · intro _ _
    exact ⟨3*q-1,by omega⟩
  · intro _
    exact ⟨6*q-3,by omega⟩

theorem positive_output (h : Basic n z s x a r b) : 0 < s*n*z+b := by
  have hn := h.min
  have hz := h.den
  obtain ⟨hs,hu,_⟩ := h.roots
  have hx := h.cell.1
  have ha := h.total.1
  have hr := h.bigE.1
  have hd := h.divErr.1
  have hp : 0 ≤ n := by omega
  have h1 := Int.mul_le_mul_of_nonneg_right hu hp
  have h2 := Int.mul_self_le_mul_self hp hs
  have h3 := Int.mul_le_mul_of_nonneg_right h2 hp
  have h1a := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
  have h1b := Int.mul_le_mul_of_nonneg_right h1a (show 0 ≤ n by omega)
  have bound : (2*s+2*n+4)*n+2*s < 2*s*s*n := by polys
  have h4 := Int.mul_lt_mul_of_pos_right bound hz
  have h5 := Int.mul_lt_mul_of_pos_right hx hz
  have h6 : -(2*s+2*n+4)*z ≤ r := by polys
  have h7 := Int.mul_le_mul_of_nonneg_left h6 hp
  apply Int.lt_of_mul_lt_mul_left _ (show 0 ≤ 2*s by omega)
  polys


-- A direct nearest-even cell model for both variable roundings.
-- z clears the denominators of all dyadic meshes, not just the words.
-- At an exact power of two use the binade immediately below it.
def Dyadic (m : Int) := ∃ e : Nat, m = 2^e
theorem twice {m : Int} (h : Dyadic m) : Dyadic (2*m) := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨e+1,by rw [Int.pow_succ,Int.mul_comm]⟩
theorem pos_pow {m : Int} (h : Dyadic m) : 0 < m := by
  obtain ⟨e,rfl⟩ := h
  exact Int.pow_pos (by decide)

theorem nested {d m : Int} (hd : Dyadic d) (hm : Dyadic m) (he : d < m) :
    ∃ k : Int, 0 < k ∧ m = (2*d)*k := by
  obtain ⟨a,rfl⟩ := hd
  obtain ⟨b,rfl⟩ := hm
  induction b generalizing a with
  | zero =>
    have : 0 < (2:Int)^a := Int.pow_pos (by decide)
    rw [Int.pow_zero] at he
    omega
  | succ b ih =>
    cases a with
    | zero =>
      exact ⟨2^b,Int.pow_pos (by decide),by rw [Int.pow_zero,Int.mul_one,Int.pow_succ,Int.mul_comm]⟩
    | succ a =>
      rw [Int.pow_succ,Int.pow_succ] at he ⊢
      obtain ⟨k,hk,e⟩ := ih (a:=a) (by omega)
      exact ⟨k,hk,by rw [e]; ac_rfl⟩

-- y/d is the exact argument, v the rounded coordinate.
def Round (n y d v : Int) :=
  (y = 0 ∧ v = 0) ∨ ∃ m j : Int, Dyadic m ∧
    n*m*d < 2*(↑y.natAbs : Int) ∧ (↑y.natAbs : Int) ≤ n*m*d ∧
    -n ≤ j ∧ j ≤ n ∧ v = j*m ∧
    Within (2*(v*d-y)) (m*d) ∧
    (2*(v*d-y) = m*d ∨ 2*(v*d-y) = -(m*d) → j%2 = 0)

variable {y d v w : Int}
theorem cap (hn : 0 < n) (hd : 0 < d) (hw : Dyadic w)
    (h : Round n y d v) (hy : Within y (n*w*d)) :
    Within (2*(v*d-y)) (w*d) ∧
    (2*(v*d-y) = w*d ∨ 2*(v*d-y) = -(w*d) → ∃ j : Int, v = 2*j*w) := by
  have hp := Int.mul_pos (pos_pow hw) hd
  rcases h with ⟨rfl,rfl⟩|⟨m,j,hm,h1,_,_,_,hv,he,ht⟩
  · simp only [Within, Int.zero_mul]
    constructor
    · omega
    · intro; omega
  · have hm' : m ≤ w := by
      by_cases h' : w < m
      · obtain ⟨k,hk,hk'⟩ := nested hw hm h'
        have h2 : 2*w ≤ m := by
          have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
            (show 0 ≤ 2*w by have := pos_pow hw; omega)
          omega
        have h3 := Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_left h2 (Int.le_of_lt hn)) (Int.le_of_lt hd)
        rw [Int.mul_left_comm n 2, Int.mul_assoc 2] at h3
        unfold Within at hy
        omega
      · omega
    have hh := Int.mul_le_mul_of_nonneg_right hm' (Int.le_of_lt hd)
    unfold Within at *
    refine ⟨by omega,?_⟩
    intro eq
    have h2 : m = w := by
      by_cases h0 : m < w
      · have := Int.mul_lt_mul_of_pos_right h0 hd
        omega
      · omega
    subst m
    have hj := ht eq
    exact ⟨j/2,by rw [hv,show 2*(j/2) = j by omega]⟩

theorem on_grid (hn : 0 < n) (hd : 0 < d) (hw : Dyadic w)
    (h : Round n y d v) (hy : n*w*d < 2*(↑y.natAbs : Int)) :
    ∃ j : Int, v = j*w := by
  rcases h with ⟨_,h⟩|⟨m,j,hm,_,hu,_,_,hv,_⟩
  · exact ⟨0,by omega⟩
  · by_cases he : w < m
    · obtain ⟨k,_,hk⟩ := nested hw hm he
      exact ⟨j*2*k,by rw [hv,hk]; ac_rfl⟩
    · by_cases h' : m < w
      · obtain ⟨k,hk,hk'⟩ := nested hm hw h'
        have ht := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
          (show 0 ≤ 2*m by have := pos_pow hm; omega)
        have h1 := Int.mul_le_mul_of_nonneg_right
          (Int.mul_le_mul_of_nonneg_left (show 2*m ≤ w by omega) (Int.le_of_lt hn))
          (Int.le_of_lt hd)
        rw [Int.mul_left_comm n 2, Int.mul_assoc 2] at h1
        omega
      · exact ⟨j,by rw [hv,show m=w by omega]⟩

private theorem half_exact (hn : 0 < n)
    (hr : Round n t 1 r) (hb : Round n (n*r) (2*n) b) : 2*b = r := by
  rcases hb with ⟨he,hb⟩|⟨m,j,hm,h1,_,_,_,hj,he,_⟩
  · have hr' := Int.eq_of_mul_eq_mul_left (show n ≠ 0 by omega)
      (show n*r = n*0 by omega)
    omega
  · have hp := pos_pow hm
    have h2 : n*m < r ∨ r < -(n*m) := by
      by_cases h : n*m < r
      · exact Or.inl h
      by_cases h' : r < -(n*m)
      · exact Or.inr h'
      have hu := Int.mul_le_mul_of_nonneg_left (show r ≤ n*m by omega) (Int.le_of_lt hn)
      have hl := Int.mul_le_mul_of_nonneg_left (show -(n*m) ≤ r by omega) (Int.le_of_lt hn)
      rw [Int.mul_neg] at hl
      rw [show n*m*(2*n) = 2*(n*(n*m)) by ac_rfl] at h1
      omega
    rcases hr with ⟨_,er⟩|⟨w,i,hw,_,_,hl,hu,ei,_⟩
    · have := Int.mul_pos hn hp
      omega
    have hw' := Int.le_of_lt (pos_pow hw)
    have hh := Int.mul_le_mul_of_nonneg_right hl hw'
    have hg := Int.mul_le_mul_of_nonneg_right hu hw'
    rw [Int.neg_mul] at hh
    have h3 : m < w := Int.lt_of_mul_lt_mul_left (show n*m < n*w by omega)
      (Int.le_of_lt hn)
    obtain ⟨k,_,hk⟩ := nested hm hw h3
    have hu' : -m ≤ 2*b-r ∧ 2*b-r ≤ m := by
      obtain ⟨ha,hb⟩ := he
      constructor <;> apply Int.le_of_mul_le_mul_left _ (show 0 < 2*n by omega) <;> polys
    have e : 2*b-r = (2*(j-i*k))*m := by rw [hj,ei,hk]; polys
    rw [e] at hu'
    have := Int.le_of_mul_le_mul_right (show (-1)*m ≤ 2*(j-i*k)*m by omega) hp
    have := Int.le_of_mul_le_mul_right (show 2*(j-i*k)*m ≤ 1*m by omega) hp
    rw [show j-i*k = 0 by omega] at e
    omega

-- Scaled normalized inputs. Low endpoints are included on both
-- parities, an enlargement. The root cell is exact since odd squares
-- cannot equal a high word on the specified grid.
structure Input (n z s x a : Int) : Prop where
  min : 32 ≤ n
  mesh : n%8 = 0
  den : Dyadic z
  high : n*n ≤ x ∧ x < 4*n*n
  lattice : x%4 = 0
  range : n ≤ s ∧ s ≤ 2*n ∧ s%2 = 0
  cell : (s-1)*(s-1) < x ∧ x < (s+1)*(s+1)
  total : Within a (2*n*z)
  highGrid : x < 2*n*n → ∃ j : Int, x = n*n+2*n*j
  low : x < 2*n*n → Within a (n*z)
  word : Round n a 1 a

-- An exact signed significand of magnitude < n, with unit 4g.
theorem exact_residual (h : Input n z s x a) :
    ∃ j : Int, -n < j ∧ j < n ∧ x-s*s = j*4 := by
  obtain ⟨hs,hu,he⟩ := h.range
  obtain ⟨hl,hh⟩ := h.cell
  have hd := h.lattice
  have hm : (s*s)%4 = 0 := by
    rw [Int.mul_emod]
    have h1 : s%4 = 0 ∨ s%4 = 2 := by omega
    rcases h1 with w|w <;> rw [w] <;> decide
  have hx : x-s*s < 4*n := by
    by_cases e : s = 2*n
    · have := h.high.2
      rw [e]
      polys
    · polys
  have hx' : -4*n < x-s*s := by polys
  exact ⟨(x-s*s)/4,by omega,by omega,by omega⟩

private theorem first_size (h : Input n z s x a) (hx : x < 2*n*n) :
    2*s+1 ≤ 3*n := by
  have hn := h.min
  have he := h.cell.1
  have hg := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
  by_cases hi : 3*n ≤ 2*s
  · have := Int.mul_self_le_mul_self (show 0 ≤ 3*n-2 by omega)
      (show 3*n-2 ≤ 2*(s-1) by omega)
    polys
  · omega

private theorem second_size (h : Input n z s x a) (hx : 2*n*n ≤ x) :
    n+3 ≤ s := by
  have hn := h.min
  have he := h.cell.2
  have hg := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
  have hs := h.range.1
  by_cases hi : s < n+3
  · have := Int.mul_self_le_mul_self (show 0 ≤ s+1 by omega)
      (show s+1 ≤ n+3 by omega)
    polys
  · omega


-- Derive the entire relaxation from the two local RN operations.
theorem derive (h : Input n z s x a) (hr : Round n ((x-s*s)*z+a) 1 r)
    (hb : Round n (n*r) (2*s) b) : Basic n z s x a r b := by
  have hn := h.min
  have hn' : 0 < n := by omega
  have hz := pos_pow h.den
  have hw := twice (twice h.den)
  have ht : Dyadic (8*z) := by
    have e := twice hw
    rw [← Int.mul_assoc,← Int.mul_assoc] at e
    exact e
  obtain ⟨hs,hu,_⟩ := h.range
  have hd : 0 < 2*s := by omega
  have hi := Int.mul_lt_mul_of_pos_right h.cell.1 hz
  have hj := Int.mul_lt_mul_of_pos_right h.cell.2 hz
  have hp := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt hz)
  have h0 := Int.mul_le_mul_of_nonneg_right hs (Int.le_of_lt hz)
  have hl := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt hz)
  have ha := h.total
  unfold Within at ha
  have he : Within (r-((x-s*s)*z+a)) (4*z) := by
    have h1 := (cap hn' (by decide) ht hr (by constructor <;> polys)).1
    unfold Within at *
    omega
  have hsmall (hx : x < 2*n*n) := cap hn' (by decide) hw hr
    (by
      obtain ⟨al,au⟩ := h.low hx
      have := Int.mul_le_mul_of_nonneg_right (first_size h hx) (Int.le_of_lt hz)
      constructor <;> polys)
  have hr' : Within r (4*s*z) := by
    by_cases hx : x < 2*n*n
    · obtain ⟨al,au⟩ := h.low hx
      obtain ⟨el,eu⟩ := (hsmall hx).1
      constructor <;> polys
    · obtain ⟨el,eu⟩ := he
      have := Int.mul_le_mul_of_nonneg_right (second_size h (by omega)) (Int.le_of_lt hz)
      constructor <;> polys
  refine ⟨hn,h.mesh,hz,h.high,h.range,h.cell,h.total,he,?_,?_,h.highGrid,
    h.low,?_,?_,?_,?_,?_,?_⟩
  · have e := Int.mul_le_mul_of_nonneg_left hr'.1 (Int.le_of_lt hn')
    have f := Int.mul_le_mul_of_nonneg_left hr'.2 (Int.le_of_lt hn')
    obtain ⟨al,au⟩ := (cap hn' hd (twice h.den) hb (by constructor <;> polys)).1
    constructor <;> polys
  · intro eq
    rw [eq] at hb
    exact half_exact hn' hr hb
  · intro hx
    have := (hsmall hx).1
    unfold Within at *
    omega
  · intro _ ht'
    apply on_grid hn' (by decide) h.den h.word
    unfold Within at ht'
    omega
  · intro _ hgt ha'
    have hv := (cap hn' (by decide) (twice h.den) hr
      (by obtain ⟨_,_⟩ := ha'; constructor <;> polys)).1
    unfold Within at hv
    omega
  · intro _ hgt
    obtain ⟨j,hj'⟩ := on_grid hn' (by decide) hw hr
      (by
        rw [Int.mul_one,← Int.mul_assoc 2 2,Int.mul_left_comm n,
          show (2:Int)*2*(n*z) = 2*(2*n*z) by polys]
        unfold Within at hgt
        omega)
    exact ⟨j,by rw [hj']; polys⟩
  · intro hx ht'
    obtain ⟨j,hj'⟩ := (hsmall hx).2 (by omega)
    exact ⟨j,by rw [hj']; polys⟩
  · intro hx
    have hi' := Int.mul_lt_mul_of_pos_left hx hn'
    have hh : n*(2*z)*(2*s) = 2*(n*(2*s*z)) := by ac_rfl
    obtain ⟨j,hj'⟩ := on_grid hn' hd (twice h.den) hb (by rw [hh]; omega)
    exact ⟨j,by rw [hj']; polys⟩

theorem direct (hn : 128 ≤ n) (h : Input n z s x a) (hr : Round n ((x-s*s)*z+a) 1 r)
    (hb : Round n (n*r) (2*s) b) :
    let Z := s*n*z+b
    let X := x*z+a
    0 < Z ∧
    4*D n*(Z*Z-n*n*(X*z)) ≤ C n*(X*z) ∧
    (4*D n*(Z*Z-n*n*(X*z)) = C n*(X*z) ↔ x = n*n+6*n ∧ a = (n-6)*z) := by
  have t : Trace n z s x a r b := ⟨derive h hr hb,hn⟩
  dsimp
  rw [squared_identity]
  exact ⟨positive_output t.toBasic,bound_iff t⟩

theorem direct_example :
    Input 128 1 130 17152 122 ∧ Round 128 ((17152-130*130)*1+122) 1 376 ∧
    Round 128 (128*376) (2*130) 186 := by
  refine ⟨⟨by decide,by decide,⟨0,rfl⟩,by decide,by decide,by decide,by decide,
    by constructor <;> decide,fun _ => ⟨3,by decide⟩,fun _ => by constructor <;> decide,
    Or.inr ⟨1,122,⟨0,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩⟩,
    Or.inr ⟨4,94,⟨2,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨2,93,⟨1,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩⟩


-- The last two differences. A rounded result is at least as close
-- as any candidate on a mesh spanning the exact input.
private theorem divides {m w : Int} (hm : Dyadic m) (hw : Dyadic w) (h : m ≤ w) :
    ∃ k : Int, w = m*k := by
  by_cases hh : m < w
  · obtain ⟨j,_,hj⟩ := nested hm hw hh
    exact ⟨2*j,by rw [hj]; ac_rfl⟩
  · exact ⟨1,by omega⟩

private theorem best {c : Int} (hn : 0 < n) (hw : Dyadic w) (ho : Round n y 1 v)
    (hy : Within y (n*w)) (hc : ∃ i : Int, c = i*w) :
    Within (v-y) (↑(c-y).natAbs) := by
  rcases ho with ⟨e,h⟩|⟨m,j,hm,h1,_,_,_,hv,he,_⟩
  · constructor <;> omega
  have hp := pos_pow hm
  have hm' : m ≤ w := by
    by_cases h : w < m
    · obtain ⟨k,hk,hk'⟩ := nested hw hm h
      have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
        (show 0 ≤ 2*w by have := pos_pow hw; omega)
      have h3 := Int.mul_le_mul_of_nonneg_left (show 2*w ≤ m by omega) (Int.le_of_lt hn)
      rw [Int.mul_left_comm n 2] at h3
      unfold Within at hy
      omega
    · omega
  obtain ⟨k,hk⟩ := divides hm hw hm'
  obtain ⟨i,hi⟩ := hc
  have h0 : v-c = (j-i*k)*m := by rw [hv,hi,hk]; polys
  unfold Within at he
  by_cases ht : j-i*k = 0
  · rw [ht] at h0
    constructor <;> omega
  by_cases hl : j-i*k < 0
  · have := Int.mul_le_mul_of_nonneg_right (show j-i*k ≤ -1 by omega) (Int.le_of_lt hp)
    constructor <;> omega
  · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ j-i*k by omega) (Int.le_of_lt hp)
    constructor <;> omega

theorem exact_on (hn : 0 < n) (hw : Dyadic w) (ho : Round n y 1 v)
    (hy : Within y (n*w)) (hc : ∃ i : Int, y = i*w) : v = y := by
  have ht := best hn hw ho hy hc
  unfold Within at ht
  omega

theorem small_correction (h : Basic n z s x a r b) :
    Within b (2*n*z) := by
  have hn := h.min
  have hz := h.den
  obtain ⟨hs,hu,_⟩ := h.roots
  obtain ⟨hl,hh⟩ := h.divErr
  have hp : 0 < 2*s := by omega
  have bound : Within r ((4*s-4)*z) := by
    by_cases e : x < 2*n*n
    · have hr := rcap (F:=2*n) h.cell hz (by
        obtain ⟨_,_⟩ := h.low e; constructor <;> polys) (h.smallE e)
      have := Int.mul_le_mul_of_nonneg_right
        (show 4*s+2+2*n+2*2 ≤ 2*(4*s-4) by omega) (Int.le_of_lt hz)
      obtain ⟨_,_⟩ := hr
      constructor <;> polys
    · have hs' : n+5 ≤ s := by
        have hh' := h.cell.2
        have := Int.mul_self_le_mul_self (show 0 ≤ n by omega) hs
        have := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
        by_cases ht : s ≤ n+4
        · have := Int.mul_self_le_mul_self (show 0 ≤ s+1 by omega)
            (show s+1 ≤ n+5 by omega)
          polys
        · omega
      have hr := rcap (F:=4*n) h.cell hz (by
        obtain ⟨_,_⟩ := h.total; constructor <;> polys) h.bigE
      have := Int.mul_le_mul_of_nonneg_right
        (show 4*s+2+4*n+2*4 ≤ 2*(4*s-4) by omega) (Int.le_of_lt hz)
      obtain ⟨_,_⟩ := hr
      constructor <;> polys
  have := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt hz)
  have := Int.mul_le_mul_of_nonneg_left bound.1 (show 0 ≤ n by omega)
  have := Int.mul_le_mul_of_nonneg_left bound.2 (show 0 ≤ n by omega)
  constructor <;> apply Int.le_of_mul_le_mul_left _ hp <;> polys

private theorem mul_pow (h : Dyadic n) (g : Dyadic z) : Dyadic (n*z) := by
  obtain ⟨e,rfl⟩ := g
  induction e with
  | zero => simpa using h
  | succ e ih =>
    rw [Int.pow_succ,← Int.mul_assoc, Int.mul_comm _ 2]
    exact twice ih

-- Use d for the rounded h−s and L for the returned signed low.
theorem fast {H L : Int} (hp : Dyadic n) (hz' : Dyadic z)
    (h : Basic n z s x a r b) (hb : Round n (n*r) (2*s) b)
    (hh : Round n (s*n*z+b) 1 H) (hd : Round n (H-s*n*z) 1 d)
    (hl : Round n (b-d) 1 L) : H+L = s*n*z+b := by
  have hn := h.min
  have hn' : 0 < n := by omega
  have hz := h.den
  have hw := mul_pow hp hz'
  have pw := pos_pow hw
  obtain ⟨hs,hu,he⟩ := h.roots
  obtain ⟨ba,bb⟩ := small_correction h
  have h0 := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt pw)
  have h1 := Int.mul_le_mul_of_nonneg_right hs (Int.le_of_lt pw)
  have h2 := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt pw)
  have el : Within (H-(s*n*z+b)) (↑b.natAbs) := by
    have h3 : (↑(s*n*z-(s*n*z+b)).natAbs : Int) = ↑b.natAbs := by omega
    by_cases e : s = 2*n
    · have hm := h.mesh
      have h4 : s = (s/4)*4 := by omega
      have t := best hn' (twice (twice hw)) hh (by constructor <;> polys)
        (c:=s*n*z) ⟨s/4,by
          calc
            _ = (s/4*4)*n*z := by rw [← h4]
            _ = _ := by generalize s/4 = j; polys⟩
      rw [h3] at t
      exact t
    · have hm := h.mesh
      have h4 : s = (s/2)*2 := by omega
      have := Int.mul_le_mul_of_nonneg_right (show s ≤ 2*n-2 by omega) (Int.le_of_lt pw)
      have t := best hn' (twice hw) hh (by constructor <;> polys)
        (c:=s*n*z) ⟨s/2,by
          calc
            _ = (s/2*2)*n*z := by rw [← h4]
            _ = _ := by generalize s/2 = j; polys⟩
      rw [h3] at t
      exact t
  have h3 := on_grid hn' (by decide) hw hh (by
    have lo : n*(n*z) < 2*(s*n*z+b) := by polys
    omega)
  obtain ⟨i,hi⟩ := h3
  have h4 : H-s*n*z = (i-s)*(n*z) := by rw [hi]; polys
  unfold Within at el
  have h5 : (↑b.natAbs : Int) ≤ 2*(n*z) := by rw [← Int.mul_assoc]; omega
  have de := exact_on hn' hw hd (by
    rw [Int.mul_assoc s] at el ⊢
    constructor <;> omega) ⟨i-s,h4⟩
  have he' : L = b-d := by
    rcases hb with ⟨_,eb⟩|⟨m,j,hm,ha,_,hjl,hju,ej,_,_⟩
    · exact exact_on hn' hw hl (by constructor <;> omega) ⟨0,by omega⟩
    have hm' : m ≤ n*z := by
      have ht : -((n*z)*n) ≤ r ∧ r ≤ (n*z)*n := by
        obtain ⟨u,v⟩ := rcap (F:=4*n) h.cell hz (by
          obtain ⟨_,_⟩ := h.total; constructor <;> polys) h.bigE
        have := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt hz)
        have := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt hz)
        constructor <;> polys
      have h6 := Int.mul_le_mul_of_nonneg_left ht.1 (Int.le_of_lt hn')
      have h7 := Int.mul_le_mul_of_nonneg_left ht.2 (Int.le_of_lt hn')
      rw [Int.mul_neg] at h6
      have h8 : n*m*(2*s) < n*(n*z)*(2*s) := by
        have := Int.mul_le_mul_of_nonneg_left hs (Int.le_of_lt
          (Int.mul_pos hn' pw))
        have hl' : 2*(↑(n*r).natAbs : Int) ≤ 2*(n*((n*z)*n)) := by omega
        polys
      exact Int.le_of_lt (Int.lt_of_mul_lt_mul_left
        (Int.lt_of_mul_lt_mul_right h8 (by omega)) (Int.le_of_lt hn'))
    obtain ⟨k,hk⟩ := divides hm hw hm'
    have dm : d = ((i-s)*k)*m := by rw [de,h4,hk]; ac_rfl
    have bm : (↑b.natAbs : Int) ≤ n*m := by
      have hlow := Int.mul_le_mul_of_nonneg_right hjl (Int.le_of_lt (pos_pow hm))
      have := Int.mul_le_mul_of_nonneg_right hju (Int.le_of_lt (pos_pow hm))
      rw [Int.neg_mul] at hlow
      omega
    exact exact_on hn' hm hl (by constructor <;> omega)
      ⟨j-(i-s)*k,by rw [ej,dm,Int.sub_mul j]⟩
  omega

-- In units of g the winning total is D n and twice the winning
-- output is U n. Thus the upper comparison is directly Z²/X.
def U (n : Int) := 2*n*n+7*n-12

private theorem comparison {Z X : Int} (hn : 128 ≤ n) (hz : 0 < z) (hx : 0 < X)
    (h1 : -5*(X*z) < Z*Z-n*n*(X*z))
    (h2 : (3*n*n-8)*(3*n*n-8) < 9*n*n*(n*n-5))
    (h3 : 4*D n*(48*n*n+64) < 9*n*n*C n)
    (h4 : 4*D n*(Z*Z-n*n*(X*z)) ≤ C n*(X*z)) :
    (3*n*n-8)*(3*n*n-8)*(X*z) < 9*n*n*(Z*Z) ∧
    4*D n*((3*n*n+8)*(3*n*n+8)) < 9*n*n*(U n*U n) ∧
    4*D n*(Z*Z) ≤ U n*U n*(X*z) ∧
    (4*D n*(Z*Z) = U n*U n*(X*z) ↔
      4*D n*(Z*Z-n*n*(X*z)) = C n*(X*z)) := by
  have h5 := Int.mul_lt_mul_of_pos_right h2 (Int.mul_pos hx hz)
  have h6 := Int.mul_lt_mul_of_pos_left h1
    (Int.mul_pos (show 0 < 9*n by omega) (show 0 < n by omega))
  have eq : U n*U n = 4*D n*(n*n)+C n := by unfold U D C; polys
  rw [eq]
  refine ⟨by polys,?_,?_,?_⟩
  · unfold C D at *
    polys
  · rw [Int.mul_sub] at h4
    rw [Int.add_mul,Int.mul_assoc (4*D n)]
    omega
  · rw [Int.mul_sub,Int.add_mul,Int.mul_assoc (4*D n)]
    omega

-- All operations, including the fused residual and the returned low.
-- The two strict inequalities compare to the symmetric margin (8/3)g.
theorem normalized {e H L : Int} (hn : 128 ≤ n) (hp : Dyadic n) (h : Input n z s x a)
    (he : Round n ((x-s*s)*z) 1 e)
    (hr : Round n (e+a) 1 r) (hb : Round n (n*r) (2*s) b)
    (hh : Round n (s*n*z+b) 1 H) (hd : Round n (H-s*n*z) 1 d)
    (hl : Round n (b-d) 1 L) :
    let Z := H+L
    let X := x*z+a
    0 < Z ∧ 0 < X ∧
    (3*n*n-8)*(3*n*n-8)*(X*z) < 9*n*n*(Z*Z) ∧
    4*D n*((3*n*n+8)*(3*n*n+8)) < 9*n*n*(U n*U n) ∧
    4*D n*(Z*Z) ≤ U n*U n*(X*z) ∧
    (4*D n*(Z*Z) = U n*U n*(X*z) ↔ x = n*n+6*n ∧ a = (n-6)*z) := by
  have hz := pos_pow h.den
  obtain ⟨i,h1,h2,h3⟩ := exact_residual h
  have hw := twice (twice h.den)
  have hx : (x-s*s)*z = i*(2*(2*z)) := by rw [h3]; polys
  have ee := exact_on (by omega) hw he (by
    have hh := pos_pow hw
    have := Int.mul_lt_mul_of_pos_right h1 hh
    have := Int.mul_lt_mul_of_pos_right h2 hh
    rw [hx]
    constructor <;> polys) ⟨i,hx⟩
  rw [ee] at hr
  have ht := derive h hr hb
  obtain ⟨hx',hlo,hlo',hhi⟩ := underestimate ⟨ht,hn⟩
  rw [← squared_identity] at hlo
  obtain ⟨hz',hu,heq⟩ := direct hn h hr hb
  obtain ⟨v,w,f,g⟩ := comparison hn hz hx' hlo hlo' hhi hu
  dsimp
  rw [fast hp h.den ht hb hh hd hl]
  exact ⟨hz',hx',v,w,f,g.trans heq⟩

-- A complete trace at p = 7. The middle addition rounds a tie up.
theorem operations_example :
    Dyadic 128 ∧ Input 128 1 130 17152 122 ∧ Round 128 (17152+122) 1 17152 ∧
    Round 128 ((17152-130*130)*1) 1 252 ∧ Round 128 (252+122) 1 376 ∧
    Round 128 (128*376) (2*130) 186 ∧ Round 128 (130*128*1+186) 1 16896 ∧
    Round 128 (16896-130*128*1) 1 256 ∧ Round 128 (186-256) 1 (-70) := by
  obtain ⟨h,hr,hb⟩ := direct_example
  exact ⟨⟨7,rfl⟩,h,
    Or.inr ⟨256,67,⟨8,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨2,126,⟨1,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,hr,hb,
    Or.inr ⟨256,66,⟨8,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨2,128,⟨1,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩,
    Or.inr ⟨1,-70,⟨0,rfl⟩,by decide,by decide,by decide,by decide,by decide,
      by constructor <;> decide,by decide⟩⟩

end Square
#print axioms Square.fast
#print axioms Square.normalized
#print axioms Square.operations_example
#print axioms Square.positive_output
#print axioms Square.bound_iff
#print axioms Square.unique_maximum
#print axioms Square.attained
#print axioms Square.squared_identity
#print axioms Square.winner_value
#print axioms Square.underestimate
#print axioms Square.exact_residual
#print axioms Square.derive
#print axioms Square.direct
#print axioms Square.direct_example
