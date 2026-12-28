/- dIHlHIb. AI-generated mathematics and code. No human review. -/
import Values
namespace Square.RealError
set_option maxHeartbeats 1200000


def valid (R : Fraction) := 0 < R.num ∧ 0 < R.den
def leR (R S : Fraction) := R.num*S.den ≤ S.num*R.den

variable {R S : Fraction} {a b c d : Int}

theorem sqNonneg (z : Int) : 0 ≤ z*z := by
  by_cases h : 0 ≤ z
  · exact Int.mul_nonneg h h
  · simpa [Int.neg_mul,Int.mul_neg] using Int.mul_nonneg (by omega : 0 ≤ -z) (by omega : 0 ≤ -z)

theorem higher (hr : valid R) (hs : valid S) (h : leR R S)
    (x : above R a b) : above S a b := by
  unfold above at *
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt hr.2)
  calc
    _ = R.den*a*a*S.den := by ac_rfl
    _ < R.num*b*b*S.den := Int.mul_lt_mul_of_pos_right x hs.2
    _ = R.num*S.den*(b*b) := by ac_rfl
    _ ≤ S.num*R.den*(b*b) := Int.mul_le_mul_of_nonneg_right h (sqNonneg _)
    _ = _ := by ac_rfl

-- Root comparisons are downward closed on nonnegative rationals.
theorem down (hr : valid R) (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 < d)
    (le : a*d ≤ c*b) (h : above R c d) : above R a b := by
  have h0 := Int.mul_nonneg ha (Int.le_of_lt hd)
  have h1 := Int.le_trans h0 le
  have sq := Int.le_trans (Int.mul_le_mul_of_nonneg_right le h0)
    (Int.mul_le_mul_of_nonneg_left le h1)
  unfold above at *
  apply Int.lt_of_mul_lt_mul_right _ (sqNonneg d)
  calc
    _ = R.den*(a*d*(a*d)) := by ac_rfl
    _ ≤ R.den*(c*b*(c*b)) := Int.mul_le_mul_of_nonneg_left sq (Int.le_of_lt hr.2)
    _ = R.den*c*c*(b*b) := by ac_rfl
    _ < R.num*d*d*(b*b) := Int.mul_lt_mul_of_pos_right h (Int.mul_pos hb hb)
    _ = _ := by ac_rfl

-- Pick the first grid numerator a ≥ q whose square reaches R.
private theorem first (P : Int → Prop) (q u : Int) (h : q ≤ u) (hu : P u) :
    ∃ a, q ≤ a ∧ a ≤ u ∧ P a ∧ (a=q ∨ ¬ P (a-1)) := by
  suffices ∀ n : Nat, ∀ t : Int, q ≤ t → t-q ≤ n → P t →
      ∃ a, q ≤ a ∧ a ≤ t ∧ P a ∧ (a=q ∨ ¬ P (a-1)) from
    this (u-q).toNat u h (by omega) hu
  intro n
  induction n with
  | zero => intro t h1 h2 h3; exact ⟨t,h1,by omega,h3,Or.inl (by omega)⟩
  | succ n ih =>
    intro t h1 h2 h3
    by_cases e : t=q
    · exact ⟨t,h1,by omega,h3,Or.inl e⟩
    by_cases s : P (t-1)
    · obtain ⟨a,p,r,z,w⟩ := ih (t-1) (by omega) (by omega) s
      exact ⟨a,p,by omega,z,w⟩
    exact ⟨t,h1,by omega,h3,Or.inr s⟩

-- Strict separation by a rational point, without assuming completeness.
theorem between (hr : valid R) (hs : valid S) (gt : R.num*S.den < S.num*R.den)
    (one : S.den < S.num) : ∃ a q, 0 < q ∧ q ≤ a ∧ ¬ above R a q ∧ above S a q := by
  let k := R.num+1
  let q := R.den*(2*k)*S.den+1
  have pk : 0 < k := by have := hr.1; unfold k; omega
  have pq : 0 < q := by
    have := Int.mul_pos (Int.mul_pos hr.2 (Int.mul_pos (by decide : (0:Int)<2) pk)) hs.2
    unfold q; omega
  have qq := Int.mul_pos pq pq
  have lo : q ≤ k*q := by
    have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.le_of_lt pq)
    simpa using h
  have top : R.num*q*q ≤ R.den*(k*q)*(k*q) := by
    have t : R.num ≤ R.den*k := by
      have h := Int.mul_le_mul_of_nonneg_right (show 1 ≤ R.den by have := hr.2; omega)
        (Int.le_of_lt pk)
      rw [Int.one_mul] at h
      unfold k at *; omega
    calc
      _ ≤ R.den*k*q*q := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_right t (Int.le_of_lt pq)) (Int.le_of_lt pq)
      _ = R.den*(k*q)*q := by ac_rfl
      _ ≤ _ := Int.mul_le_mul_of_nonneg_left lo
        (Int.le_of_lt (Int.mul_pos hr.2 (Int.mul_pos pk pq)))
  obtain ⟨a,ha,ub,pa,prev⟩ := first (fun a => R.num*q*q ≤ R.den*a*a) q (k*q) lo top
  refine ⟨a,q,pq,ha,Int.not_lt.mpr pa,?_⟩
  unfold above
  rcases prev with eq|lt
  · rw [eq]; exact Int.mul_lt_mul_of_pos_right (Int.mul_lt_mul_of_pos_right one pq) pq
  have pe : R.den*a*a < R.num*q*q+R.den*(2*a) := by
    change ¬ R.num*q*q ≤ R.den*(a-1)*(a-1) at lt
    simp only [Int.mul_sub,Int.mul_one,Int.sub_mul] at lt
    rw [Int.mul_left_comm R.den 2]
    have := hr.2; omega
  have small : R.den*(2*a)*S.den < q*q := by
    calc
      _ ≤ R.den*(2*(k*q))*S.den := Int.mul_le_mul_of_nonneg_right
        (Int.mul_le_mul_of_nonneg_left (Int.mul_le_mul_of_nonneg_left ub (by decide))
          (Int.le_of_lt hr.2)) (Int.le_of_lt hs.2)
      _ = (R.den*(2*k)*S.den)*q := by ac_rfl
      _ < _ := Int.mul_lt_mul_of_pos_right (show R.den*(2*k)*S.den < q by unfold q;omega) pq
  apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt hr.2)
  calc
    _ = R.den*a*a*S.den := by ac_rfl
    _ < (R.num*q*q+R.den*(2*a))*S.den := Int.mul_lt_mul_of_pos_right pe hs.2
    _ = R.num*S.den*(q*q)+R.den*(2*a)*S.den := by rw [Int.add_mul]; ac_rfl
    _ ≤ (R.num*S.den+1)*(q*q) := by rw [Int.add_mul (R.num*S.den) 1,Int.one_mul]; omega
    _ ≤ S.num*R.den*(q*q) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt qq)
    _ = _ := by ac_rfl

theorem compare (hr : valid R) (hs : valid S) (le : leR R S)
    (hc : 0 < c) (cd : c < d)
    (lo : above R (d-c) d) (hi : above S (d+c) d) :
    (∀ p q, error R p q → error S p q) ∧ (error R = error S ↔ R.num*S.den=S.num*R.den) := by
  have hd : 0 < d := by omega
  have barrier : ¬ error R c d ∨ above R (d+c) d := by
    unfold error above below at *; omega
  have one : S.den < S.num := by
    have h := down hs (by decide : (0:Int)≤1) (by decide : (0:Int)<1) hd
      (by simp;omega) hi
    simpa [above] using h
  constructor
  · rintro p q ⟨hp,hq,over|⟨pq,under⟩⟩
    · exact ⟨hp,hq,Or.inl (higher hr hs le over)⟩
    have hlt : p*d < c*q := by
      by_cases e : p*d < c*q
      · exact e
      have h := down hr (by omega : 0 ≤ q-p) hq hd
        (show (q-p)*d ≤ (d-c)*q by rw [Int.sub_mul,Int.sub_mul,Int.mul_comm q]; omega) lo
      exact False.elim (Int.not_lt.mpr (Int.le_of_lt h) under)
    have h := down hs (by omega : 0 ≤ q+p) hq hd
      (show (q+p)*d ≤ (d+c)*q by rw [Int.add_mul,Int.add_mul,Int.mul_comm q];omega) hi
    exact ⟨hp,hq,Or.inl h⟩
  constructor
  · intro eq
    have h : error R c d := by rw [eq];exact ⟨by omega,hd,Or.inl hi⟩
    have big := barrier.resolve_left (fun x => x h)
    apply Int.le_antisymm le
    apply Int.le_of_not_gt
    intro gt
    obtain ⟨a,q,hq,ha,small,large⟩ := between hr hs gt one
    have e : error R (a-q) q := by
      rw [eq]
      exact ⟨by omega,hq,Or.inl (by rw [show q+(a-q)=a by omega];exact large)⟩
    rcases e.2.2 with p|⟨p,u⟩
    · rw [show q+(a-q)=a by omega] at p; exact small p
    have h' := down hr (by omega : 0 ≤ q-(a-q)) hq hd
      (show (q-(a-q))*d ≤ (d+c)*q by
        rw [Int.sub_mul,Int.add_mul,Int.mul_comm q]
        have := Int.mul_nonneg (by omega : 0 ≤ a-q) (Int.le_of_lt hd)
        have := Int.mul_pos hc hq
        omega) big
    exact Int.not_lt.mpr (Int.le_of_lt h') u
  · intro eq
    funext p q
    apply propext
    have aboveIff (a b) : above R a b ↔ above S a b :=
      ⟨higher hr hs le,higher hs hr (show S.num * R.den ≤ R.num * S.den by omega)⟩
    have belowIff (a b) : below R a b ↔ below S a b := by
      have e : R.num*b*b*S.den = S.num*b*b*R.den := by
        rw [show R.num*b*b*S.den = R.num*S.den*(b*b) by ac_rfl,eq]; ac_rfl
      have w : R.den*a*a*S.den = S.den*a*a*R.den := by ac_rfl
      constructor
      · intro h
        have p := Int.mul_lt_mul_of_pos_right h hs.2
        rw [e,w] at p
        exact Int.lt_of_mul_lt_mul_right p (Int.le_of_lt hr.2)
      · intro h
        have p := Int.mul_lt_mul_of_pos_right h hr.2
        rw [← e,← w] at p
        exact Int.lt_of_mul_lt_mul_right p (Int.le_of_lt hs.2)
    simp only [error,aboveIff,belowIff]

end Square.RealError
#print axioms Square.RealError.compare
