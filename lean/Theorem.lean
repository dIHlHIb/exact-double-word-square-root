import Small

/-! The Section 2 theorem after scaling 1 ≤ x < 4. Use units of
g = 1/n² for x, and u = 1/n for s. The remaining word coordinates
and all their meshes are in units of g/z. -/
namespace Square

-- Distribute integer products and sort factors before linear arithmetic.
local macro "polys" : tactic => `(tactic| (
  try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.neg_mul, Int.mul_neg, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.mul_one, Int.one_mul, Int.zero_mul, Int.mul_zero] at *
  try simp only [← Int.mul_assoc] at *
  all_goals omega))

structure Algorithm (n z x a s e r b H d L : Int) : Prop where
  den : Dyadic z
  high : n*n ≤ x ∧ x < 4*n*n
  pos : 0 < x*z+a
  normal : Round n (x*z+a) 1 (x*z)
  low : Round n a 1 a
  root : n ≤ s ∧ s ≤ 2*n ∧ s%2=0
  cell : (s-1)*(s-1) < x ∧ x < (s+1)*(s+1)
  fused : Round n ((x-s*s)*z) 1 e
  add : Round n (e+a) 1 r
  divide : Round n (n*r) (2*s) b
  highOut : Round n (s*n*z+b) 1 H
  diff : Round n (H-s*n*z) 1 d
  lowOut : Round n (b-d) 1 L

variable {n z x a s e r b H d L w y v : Int}

-- The mesh used by a positive input rounding below nw is at most w.
private theorem reverse_cap (hn : 0 < n) (hm : n%2=0) (hw : Dyadic w)
    (hy : 0 < y) (hv : v < n*w) (hr : Round n y 1 v) :
    Within (2*(v-y)) w := by
  rcases hr with ⟨hy',_⟩|⟨m,j,hp,h1,_,_,_,hj,he,_⟩
  · omega
  have hp' := pos_pow hp
  have hw' := pos_pow hw
  unfold Within at *
  have hl : n ≤ 2*j := by
    have : (n-1)*m < 2*j*m := by
      rw [Int.sub_mul,Int.one_mul,Int.mul_assoc,← hj]
      omega
    have := Int.lt_of_mul_lt_mul_right this (Int.le_of_lt hp')
    omega
  have hle : m ≤ w := by
    by_cases hh : w < m
    · obtain ⟨k,hk,hk'⟩ := nested hw hp hh
      have h2 := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega)
        (show 0 ≤ 2*w by omega)
      have h3 := Int.mul_le_mul_of_nonneg_left (show 2*w ≤ m by omega)
        (show 0 ≤ j by omega)
      have h4 := Int.mul_le_mul_of_nonneg_right hl (Int.le_of_lt hw')
      rw [Int.mul_left_comm] at h3
      rw [Int.mul_assoc] at h4
      omega
    · omega
  omega

-- A rounded output strictly above nw belongs to the 2w grid.
private theorem reverse_grid (hn : 0 < n) (hw : Dyadic w) (hv : n*w < v)
    (hr : Round n y 1 v) : ∃ j : Int, v = 2*w*j := by
  rcases hr with ⟨_,hv'⟩|⟨m,j,hp,_,_,_,hu,hj,_⟩
  · have := Int.mul_pos hn (pos_pow hw)
    omega
  have h1 := Int.mul_le_mul_of_nonneg_right hu (Int.le_of_lt (pos_pow hp))
  have h2 : w < m :=
    Int.lt_of_mul_lt_mul_left (show n*w < n*m by omega) (Int.le_of_lt hn)
  obtain ⟨k,_,hk⟩ := nested hw hp h2
  exact ⟨k*j,by rw [hj,hk]; ac_rfl⟩

private theorem precision (p : Nat) (hp : 5 ≤ p) :
    32 ≤ (2:Int)^p ∧ (2:Int)^p%8 = 0 := by
  induction hp with
  | refl => decide
  | step _ ih => rw [Int.pow_succ]; omega

private theorem mesh_product (hn : Dyadic n) (hz : Dyadic z) : Dyadic (n*z) := by
  obtain ⟨i,rfl⟩ := hz
  induction i with
  | zero => simpa using hn
  | succ i ih =>
    rw [Int.pow_succ,← Int.mul_assoc, Int.mul_comm _ 2]
    exact twice ih

-- Enumerate the high word by its exact rank in the two binades.
private theorem highIndex (hn : 32 ≤ n) (hm : n%8=0) (hp : Dyadic n)
    (h : Algorithm n z x a s e r b H d L) :
    x%4 = 0 ∧ (x < 2*n*n → ∃ j : Int, x = n*n+2*n*j) ∧
    ∃ i : Nat, (i:Int) < n ∧ x = Endpoints.high n i := by
  have hz := pos_pow h.den
  have hw := mesh_product hp h.den
  have hn' : 0 < n := by omega
  obtain ⟨h1,h2⟩ := h.high
  have hd : n = 4*(n/4) := by omega
  by_cases hh : x < 2*n*n
  · have hg : ∃ j : Int, x = 2*n*j := by
      by_cases he : x=n*n
      · exact ⟨n/2,by rw [he,Int.mul_comm 2,Int.mul_assoc,show 2*(n/2)=n by omega]⟩
      have ht := Int.mul_lt_mul_of_pos_right (show n*n < x by omega) hz
      rw [Int.mul_assoc] at ht
      obtain ⟨j,hj⟩ := reverse_grid hn' hw ht h.normal
      exact ⟨j,Int.eq_of_mul_eq_mul_right (show z ≠ 0 by omega)
        (hj.trans (by ac_rfl))⟩
    obtain ⟨j,hj⟩ := hg
    have he : x = n*(2*j) := by rw [hj]; ac_rfl
    rw [he] at h1 hh
    rw [Int.mul_comm 2 n,Int.mul_assoc] at hh
    have := Int.le_of_mul_le_mul_left h1 hn'
    have := Int.lt_of_mul_lt_mul_left hh (Int.le_of_lt hn')
    have hg' : x = n*n+2*n*(j-n/2) := by
      rw [hj,Int.mul_sub,show 2*n*(n/2) = n*n by
        rw [Int.mul_comm 2,Int.mul_assoc,show 2*(n/2)=n by omega]]
      omega
    refine ⟨?_,fun _ => ⟨j-n/2,hg'⟩, (j-n/2).toNat,by omega,?_⟩
    · rw [hj,hd,show 2*(4*(n/4))*j=4*(2*(n/4)*j) by ac_rfl]
      omega
    · unfold Endpoints.high
      rw [if_pos (by omega),show ((j-n/2).toNat:Int)=j-n/2 by omega]
      exact hg'.trans (by ac_rfl)
  · have hg : ∃ j : Int, x = 4*n*j := by
      by_cases he : x=2*n*n
      · exact ⟨n/2,by
          rw [he,show 4*n*(n/2) = 2*n*(2*(n/2)) by
            rw [← Int.mul_assoc,Int.mul_right_comm 2 n 2]; rfl,show 2*(n/2)=n by omega]⟩
      have ht := Int.mul_lt_mul_of_pos_right (show 2*n*n < x by omega) hz
      rw [show 2*n*n*z = n*(2*(n*z)) by ac_rfl] at ht
      obtain ⟨j,hj⟩ := reverse_grid hn' (twice hw) ht h.normal
      exact ⟨j,Int.eq_of_mul_eq_mul_right (show z ≠ 0 by omega)
        (hj.trans (by polys))⟩
    obtain ⟨j,hj⟩ := hg
    have h3 : n*(2*n) ≤ n*(4*j) := by rw [hj] at hh; polys
    have h4 : 4*n*j < 4*n*n := by rw [← hj]; exact h2
    have := Int.le_of_mul_le_mul_left h3 hn'
    have := Int.lt_of_mul_lt_mul_left h4 (show 0 ≤ 4*n by omega)
    refine ⟨by rw [hj,Int.mul_assoc]; omega,fun e => False.elim (hh e),
      j.toNat,by omega,?_⟩
    unfold Endpoints.high
    rw [if_neg (by omega),show (j.toNat:Int) = j by omega]
    exact hj.trans (by ac_rfl)


-- The exact normalization cell gives the low-word bounds, including
-- the asymmetric lower gap at the power of two x=2.
theorem inputs (hn : 32 ≤ n) (hm : n%8=0) (hp : Dyadic n)
    (h : Algorithm n z x a s e r b H d L) :
    Input n z s x a ∧ (x = 2*n*n → -(n*z) ≤ a) ∧
    ∃ i : Nat, (i:Int) < n ∧ x = Endpoints.high n i := by
  have hz := pos_pow h.den
  have hw := mesh_product hp h.den
  have hn' : 0 < n := by omega
  obtain ⟨hl,hg,hi⟩ := highIndex hn hm hp h
  have ht := Int.mul_lt_mul_of_pos_right h.high.2 hz
  have hv : x*z < n*(2*(2*(n*z))) := by polys
  have hu := reverse_cap hn' (by omega) (twice (twice hw)) h.pos hv h.normal
  refine ⟨⟨hn,hm,h.den,h.high,hl,h.root,h.cell,?_,hg,?_,h.low⟩,?_,hi⟩
  · unfold Within at *
    polys
  · intro hx
    have h0 := Int.mul_lt_mul_of_pos_right hx hz
    have hv' : x*z < n*(2*(n*z)) := by polys
    have hu' := reverse_cap hn' (by omega) (twice hw) h.pos hv' h.normal
    unfold Within at *
    omega
  · intro hx
    have := Int.mul_pos hn' hz
    by_cases ha : 0 ≤ a
    · omega
    have hv' : Within (x*z+a) (n*(2*(n*z))*1) := by
      have hpos := h.pos
      have : x*z = n*(2*(n*z)) := by rw [hx]; ac_rfl
      constructor <;> omega
    have hu' := (cap hn' (by decide) (twice hw) h.normal hv').1
    unfold Within at hu'
    omega

-- All quantities are integer cross products. For the strict lower
-- comparison use c = B/(A n²). Then Z/T > 1-c and Z*/T* > 1+c.
theorem all_precisions {p : Nat} (hp : 5 ≤ p) (hn : n = 2^p)
    (h : Algorithm n z x a s e r b H d L) :
    let Z := H+L
    let X := x*z+a
    0 < Z ∧ 0 < X ∧
    (∃ A B : Int, 0 < A ∧ 0 < B ∧ B < A*n*n ∧
      (A*n*n-B)*(A*n*n-B)*(X*z) < A*A*n*n*(Z*Z) ∧
      4*D n*((A*n*n+B)*(A*n*n+B)) < A*A*n*n*(U n*U n)) ∧
    4*D n*(Z*Z) ≤ U n*U n*(X*z) ∧
    (4*D n*(Z*Z) = U n*U n*(X*z) ↔ x = n*n+6*n ∧ a = (n-6)*z) := by
  have hv : Dyadic n := ⟨p,hn⟩
  have hfmt : 32 ≤ n ∧ n%8=0 := by rw [hn]; exact precision p hp
  obtain ⟨hin,hedge,i,hi,hx⟩ := inputs hfmt.1 hfmt.2 hv h
  have hsq := Int.mul_le_mul_of_nonneg_right hfmt.1 (show 0 ≤ n by omega)
  dsimp
  by_cases hm : 128 ≤ n
  · obtain ⟨u,v,w,t,q⟩ := normalized hm hv hin h.fused h.add h.divide h.highOut h.diff h.lowOut
    exact ⟨u,v,⟨3,8,by decide,by decide,by polys, w,t⟩,q⟩
  have hm' : n=32 ∨ n=64 := by
    by_cases h0 : n=32
    · exact Or.inl h0
    obtain ⟨j,hj,he⟩ := nested (show Dyadic 32 from ⟨5,rfl⟩) hv (by omega)
    omega
  obtain ⟨u,v,w,t,q⟩ := Endpoints.normalized_small hm' hi hx hedge hin h.fused h.add
    h.divide h.highOut h.diff h.lowOut
  exact ⟨u,v,⟨1,2,by decide,by decide,by polys,by simpa using w,by simpa using t⟩,q⟩

private theorem inside {j m : Int} (hw : Dyadic m) (hd : 0 < d) (hj : -n ≤ j ∧ j ≤ n)
    (hv : v = j*m) (hy : n*m*d < 2*y ∧ y ≤ n*m*d) (hpos : 0 < y)
    (hc : (-m*d < 2*(v*d-y) ∧ 2*(v*d-y) < m*d) ∨
      (2*(v*d-y) = m*d ∨ 2*(v*d-y) = -(m*d)) ∧ j%2=0) :
    Round n y d v := by
  have := Int.mul_pos (pos_pow hw) hd
  rw [Int.neg_mul] at hc
  exact Or.inr ⟨m,j,hw,by omega,by omega,hj.1,hj.2,hv,by
    unfold Within
    omega,by omega⟩

-- Section 2. The normalization and all operations, on the same
-- nearest-even cells as the upper bound. Here z=1 suffices.
theorem winner {p : Nat} (hp : 5 ≤ p) (hn : n = 2^p) :
    ∃ q : Int, n = 8*q ∧
      Algorithm n 1 (n*n+6*n) (n-6) (n+2) (2*n-4) (3*n-8)
        (12*q-6) (n*n+4*n) (2*n) (-4*q-6) ∧
      2*(n*n+4*n+(-4*q-6)) = U n ∧ (n*n+6*n)*1+(n-6) = D n := by
  have hv : Dyadic (2*n) := twice ⟨p,hn⟩
  have hfmt : 32 ≤ n ∧ n%8=0 := by rw [hn]; exact precision p hp
  have h0 : ∃ q : Int, 4 ≤ q ∧ n = 8*q := ⟨n/8,by omega,by omega⟩
  obtain ⟨q,hq,rfl⟩ := h0
  have hq2 := Int.mul_le_mul_of_nonneg_right hq (show 0 ≤ q by omega)
  refine ⟨q,rfl,?_,by unfold U; polys,by unfold D; polys⟩
  constructor
  · exact ⟨0,rfl⟩
  · constructor <;> polys
  · polys
  · apply inside (j:=4*q+3) hv (by omega) (by omega) (by polys) (by constructor <;> polys) (by polys)
    left; constructor <;> polys
  · apply inside (j:=8*q-6) (m:=1) ⟨0,rfl⟩ (by omega) (by omega) (by omega)
      (by constructor <;> omega) (by omega)
    left; constructor <;> omega
  · omega
  · constructor <;> polys
  · apply inside (j:=8*q-2) (m:=2) ⟨1,rfl⟩ (by omega) (by omega) (by omega)
      (by constructor <;> polys) (by polys)
    left; constructor <;> polys
  · apply inside (j:=6*q-2) (m:=4) ⟨2,rfl⟩ (by omega) (by omega) (by omega)
      (by constructor <;> omega) (by omega)
    right; exact ⟨Or.inl (by omega),by omega⟩
  · apply inside (j:=6*q-3) (m:=2) ⟨1,rfl⟩ (by omega) (by omega) (by omega)
      (by constructor <;> polys) (by polys)
    left; constructor <;> polys
  · apply inside (j:=4*q+2) hv (by omega) (by omega) (by polys) (by constructor <;> polys) (by polys)
    left; constructor <;> polys
  · apply inside (j:=8*q) (m:=2) ⟨1,rfl⟩ (by omega) (by omega) (by omega)
      (by constructor <;> polys) (by polys)
    left; constructor <;> polys
  · exact Or.inr ⟨1,-4*q-6,⟨0,rfl⟩,by omega,by omega,by omega,by omega,by omega,
      by constructor <;> omega,by omega⟩

end Square
#print axioms Square.inputs
#print axioms Square.all_precisions
#print axioms Square.winner
