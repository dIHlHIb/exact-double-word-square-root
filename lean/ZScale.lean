/- dIHlHIb. AI-generated mathematics and code. No human review. -/
import ZOrder
namespace Square.RealError
set_option maxHeartbeats 1200000

variable {n z x a s e r b H d L k : Int}

theorem cancelLT (hk : 0<k) (x y : Int) : x*k < y*k ↔ x < y :=
  ⟨fun h => Int.lt_of_mul_lt_mul_right h (Int.le_of_lt hk),
    fun h => Int.mul_lt_mul_of_pos_right h hk⟩
theorem cancelLE (hk : 0<k) (x y : Int) : x*k ≤ y*k ↔ x ≤ y :=
  ⟨fun h => Int.le_of_mul_le_mul_right h hk,fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hk)⟩
theorem cancelEQ (hk : 0<k) (x y : Int) : x*k = y*k ↔ x = y :=
  ⟨fun h => Int.eq_of_mul_eq_mul_right (by omega : k≠0) h, fun h => by rw [h]⟩

-- Cancel a common positive factor in the exact argument, including
-- the binade tests, both midpoint comparisons and the even-tie test.
theorem clearFactor (n y d v : Int) (hk : 0<k) :
    Round n (y*k) (d*k) v ↔ Round n y d v := by
  have he : (y*k=0) ↔ y=0 := by simpa using cancelEQ hk y 0
  have habs : ((y*k).natAbs : Int) = (y.natAbs : Int)*k := by
    rw [Int.natAbs_mul,Int.natCast_mul,show (k.natAbs : Int) = k by omega]
  have err : 2*(v*(d*k)-y*k) = 2*(v*d-y)*k := by
    rw [Int.mul_assoc 2,Int.sub_mul,Int.mul_assoc]
  have eq (m : Int) : -(m*(d*k)) = -(m*d)*k := by rw [Int.neg_mul,Int.mul_assoc]
  unfold Round Within
  simp only [he,habs,err,eq]
  simp only [← Int.mul_assoc _ d k,← Int.mul_assoc 2 (y.natAbs : Int) k,
    ← Int.neg_mul,cancelLT hk,cancelLE hk,cancelEQ hk]

theorem unitRound (n y v : Int) {A B : Int} (ha : 0<A) (hb : 0<B) :
    rn n A B (y*A) B v ↔ Round n y 1 v := by
  unfold rn
  rw [Int.mul_assoc,show B*A=1*(A*B) by rw [Int.one_mul,Int.mul_comm]]
  exact clearFactor _ _ _ _ (Int.mul_pos ha hb)

theorem midpoint (w : Scale) (hn : 0<n) (x t : Int) :
    (below (inp w n 1 x) (t*w.u) (2*n*w.v) ↔ 4*x < t*t) ∧
    (above (inp w n 1 x) (t*w.u) (2*n*w.v) ↔ t*t < 4*x) := by
  have u := pos_pow w.left
  have v := pos_pow w.right
  let p := n*n*w.v*w.v*w.u*w.u
  have hp : 0<p := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos hn hn) v) v) u) u
  have e : x*w.u*w.u*(2*n*w.v)*(2*n*w.v)=4*x*p := by
    unfold p; rw [show (4:Int)=2*2 by decide]; ac_rfl
  have f : n*n*1*w.v*w.v*(t*w.u)*(t*w.u) = t*t*p := by
    unfold p; rw [Int.mul_one]; ac_rfl
  simp only [below,above,inp,e,f,cancelLT hp,and_self]

theorem rootCell (w : Scale) (hn : 0<n) (hx : n*n ≤ x ∧ x < 4*n*n) (hg : x%4=0) :
    nearest w n x s ↔ (n ≤ s ∧ s ≤ 2*n ∧ s%2=0) ∧
      ((s-1)*(s-1)<x ∧ x<(s+1)*(s+1)) := by
  constructor
  · rintro ⟨hs,hu,ev,h⟩
    have odd (a : Int) (e : a%2=1) : (a*a)%4=1 := by
      have eq : a=2*(a/2)+1 := by omega
      generalize a/2 = j at eq
      rw [eq,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul,
        show 2*j*(2*j)=4*(j*j) by rw [show (4:Int)=2*2 by decide]; ac_rfl]
      omega
    have lo := odd (s-1) (by omega)
    have hi := odd (s+1) (by omega)
    refine ⟨⟨hs,hu,ev⟩,?_,?_⟩
    · by_cases he : s-2<n
      · have p := Int.mul_le_mul_of_nonneg_right (show s-1 ≤ n by omega) (show 0≤s-1 by omega)
        have q := Int.mul_le_mul_of_nonneg_left (show s-1 ≤ n by omega) (Int.le_of_lt hn)
        omega
      have p := (h (s-2) (by omega) (by omega) (by omega)).1 (by omega)
      rw [(midpoint w hn x _).1, show s+(s-2)=2*(s-1) by omega,
        show 2*(s-1)*(2*(s-1))=4*((s-1)*(s-1)) by
          rw [show (4:Int)=2*2 by decide];ac_rfl] at p
      omega
    · by_cases he : 2*n<s+2
      · have p := Int.mul_le_mul_of_nonneg_right (show 2*n ≤ s+1 by omega) (show 0≤2*n by omega)
        have q := Int.mul_le_mul_of_nonneg_left (show 2*n ≤ s+1 by omega) (show 0≤s+1 by omega)
        rw [show 2*n*(2*n)=4*n*n by rw [show (4:Int)=2*2 by decide];ac_rfl] at p
        omega
      have p := (h (s+2) (by omega) (by omega) (by omega)).2 (by omega)
      rw [(midpoint w hn x _).2, show s+(s+2)=2*(s+1) by omega,
        show 2*(s+1)*(2*(s+1))=4*((s+1)*(s+1)) by
          rw [show (4:Int)=2*2 by decide];ac_rfl] at p
      omega
  · rintro ⟨⟨hs,hu,ev⟩,lo,hi⟩
    refine ⟨hs,hu,ev,fun t ht _ et => ?_⟩
    have sq (a b : Int) (pa : 0 ≤ a) (le : a ≤ b) : a*a ≤ b*b :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_right le pa)
        (Int.mul_le_mul_of_nonneg_left le (by omega))
    rw [(midpoint w hn x _).1,(midpoint w hn x _).2]
    constructor
    · intro h
      have e := sq (s+t) (2*(s-1)) (by omega) (by omega)
      rw [show 2*(s-1)*(2*(s-1))=4*((s-1)*(s-1)) by rw [show (4:Int)=2*2 by decide];ac_rfl] at e
      omega
    · intro h
      have e := sq (2*(s+1)) (s+t) (by omega) (by omega)
      rw [show 2*(s+1)*(2*(s+1))=4*((s+1)*(s+1)) by rw [show (4:Int)=2*2 by decide];ac_rfl] at e
      omega

theorem runIff (w : Scale) (hn : 0<n) :
    Run w n z x a s e r b H d L ↔ Algorithm n z x a s e r b H d L ∧ x%4=0 := by
  have pu := pos_pow w.left
  have pv := pos_pow w.right
  by_cases hz : Dyadic z
  · have pz := pos_pow hz
    have pw := Int.mul_pos (Int.mul_pos (Int.mul_pos hn hn) pz) pv
    have py := Int.mul_pos pw pv
    have pu2 := Int.mul_pos pu pu
    have div :
        rn n w.u (n*n*z*w.v) (r*w.u*w.u*(n*w.v)) (n*n*z*w.v*w.v*(2*s*w.u)) b ↔
        Round n (n*r) (2*s) b := by
      let k := w.u*w.u*(n*n*z*w.v*w.v)
      have pk : 0<k := Int.mul_pos pu2 py
      unfold rn
      rw [show r*w.u*w.u*(n*w.v)*(n*n*z*w.v) = n*r*k by unfold k;ac_rfl,
          show n*n*z*w.v*w.v*(2*s*w.u)*w.u = 2*s*k by unfold k;ac_rfl]
      exact clearFactor _ _ _ _ pk
    constructor
    · intro h
      have root := (rootCell w hn h.high h.grid).mp h.root
      exact ⟨⟨hz,h.high,h.pos,(unitRound _ _ _ pu2 py).mp h.normal,
        (unitRound _ _ _ pu2 py).mp h.low,root.1,root.2,
        (unitRound _ _ _ pu2 py).mp h.fused,(unitRound _ _ _ pu2 py).mp h.add,
        div.mp h.divide,(unitRound _ _ _ pu pw).mp h.highOut,
        (unitRound _ _ _ pu pw).mp h.diff,(unitRound _ _ _ pu pw).mp h.lowOut⟩,h.grid⟩
    · rintro ⟨h,g⟩
      exact ⟨hz,h.high,g,h.pos,(unitRound _ _ _ pu2 py).mpr h.normal,
        (unitRound _ _ _ pu2 py).mpr h.low,(rootCell w hn h.high g).mpr ⟨h.root,h.cell⟩,
        (unitRound _ _ _ pu2 py).mpr h.fused,(unitRound _ _ _ pu2 py).mpr h.add,
        div.mpr h.divide,(unitRound _ _ _ pu pw).mpr h.highOut,
        (unitRound _ _ _ pu pw).mpr h.diff,(unitRound _ _ _ pu pw).mpr h.lowOut⟩
  · exact ⟨fun h => False.elim (hz h.den),fun h => False.elim (hz h.1.den)⟩

end Square.RealError
#print axioms Square.RealError.rootCell
#print axioms Square.RealError.runIff
