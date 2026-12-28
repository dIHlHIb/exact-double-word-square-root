/- dIHlHIb. AI-generated mathematics and code. No human review. -/
import ZScale
namespace Square.RealError
set_option maxHeartbeats 1200000

variable {n z x a s e r b H d L X Z : Int}

def reduced (n z X Z : Int) : Fraction := ⟨Z*Z, n*n*(X*z)⟩

theorem unscale (w : Scale) (hn : 0<n) (hz : 0<z) (X Z : Int) :
    error (ratio (inp w n z X) (result w n z Z)) = error (reduced n z X Z) := by
  have pu := pos_pow w.left
  have pv := pos_pow w.right
  let k := n*n*z*w.u*w.u*w.v*w.v
  have pk : 0<k := Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos
    (Int.mul_pos (Int.mul_pos hn hn) hz) pu) pu) pv) pv
  let R := ratio (inp w n z X) (result w n z Z)
  have num : R.num = Z*Z*k := by
    unfold R ratio result inp k; dsimp only; ac_rfl
  have den : R.den = n*n*(X*z)*k := by
    unfold R ratio result inp k; dsimp only; ac_rfl
  change error R = _
  funext i j
  have top (v : Int) : R.num*v*v=Z*Z*v*v*k := by rw [num]; ac_rfl
  have bot (v : Int) : R.den*v*v=n*n*(X*z)*v*v*k := by rw [den]; ac_rfl
  simp only [error,above,below,top,bot,cancelLT pk,reduced]

theorem identify (w : Scale) (hn : 0<n) (z x a : Int) :
    attainedAt w n z x a ↔ x=n*n+6*n ∧ a=(n-6)*z := by
  have pu := pos_pow w.left
  have pv := pos_pow w.right
  let k := w.u*w.u*(n*n*w.v*w.v)
  have pk : 0<k := Int.mul_pos (Int.mul_pos pu pu) (Int.mul_pos (Int.mul_pos (Int.mul_pos hn hn) pv) pv)
  have aux (t s i : Int) :
      (inp w n t i).num*(n*n*w.v*w.v) = s*w.u*w.u*(inp w n t i).den ↔ i=s*t := by
    change i*w.u*w.u*(n*n*w.v*w.v) = s*w.u*w.u*(n*n*t*w.v*w.v) ↔ _
    rw [show i*w.u*w.u*(n*n*w.v*w.v)=i*k by unfold k;ac_rfl,
        show s*w.u*w.u*(n*n*t*w.v*w.v)=s*t*k by unfold k;ac_rfl,cancelEQ pk]
  simp only [attainedAt,aux,Int.mul_one]

theorem format {p : Nat} (hp : 5 ≤ p) (en : n=2^p) : 32 ≤ n ∧ n%8=0 := by
  subst n
  induction hp with
  | refl => decide
  | step h ih => rw [Int.pow_succ]; omega

theorem signs (hn : 32 ≤ n) : 0<D n ∧ 0<U n := by
  unfold D U
  have h := Int.mul_pos (show 0<n by omega) (show 0<n by omega)
  rw [Int.mul_assoc 2]; omega

-- All integer comparisons below follow from the original normalized proof.
-- The common positive n² cancels in the upper comparison.
theorem transfer {p : Nat} (hp : 5 ≤ p) (en : n=2^p)
    (h : Algorithm n z x a s e r b H d L) :
    let R := reduced n z (x*z+a) (H+L)
    0 < H+L ∧ above (optimum n) 1 1 ∧
    (∀ i j, error R i j → error (optimum n) i j) ∧
    (error R = error (optimum n) ↔ x=n*n+6*n ∧ a=(n-6)*z) := by
  have fmt := (format hp en).1
  have hn : 0<n := by omega
  obtain ⟨hD,hU⟩ := signs fmt
  obtain ⟨hZ,hX,⟨A,B,hA,hB,hBA,lower,upper⟩,le,uniq⟩ := all_precisions hp en h
  let X := x*z+a
  let Z := H+L
  let R := reduced n z X Z
  let S := optimum n
  have sq := Int.mul_pos hn hn
  have hr : valid R := ⟨Int.mul_pos hZ hZ, Int.mul_pos sq (Int.mul_pos hX (pos_pow h.den))⟩
  have hs : valid S := ⟨Int.mul_pos hU hU,Int.mul_pos (Int.mul_pos
    (Int.mul_pos (by decide : (0:Int)<4) hn) hn) hD⟩
  have f : R.num*S.den = 4*D n*(Z*Z)*(n*n) := by
    change Z*Z*(4*n*n*D n)=_; ac_rfl
  have g : S.num*R.den = U n*U n*(X*z)*(n*n) := by
    change U n*U n*(n*n*(X*z))=_; ac_rfl
  have u : leR R S := by
    unfold leR; rw [f,g,cancelLE sq]; exact le
  have eq : R.num*S.den=S.num*R.den ↔ x=n*n+6*n ∧ a=(n-6)*z := by
    rw [f,g,cancelEQ sq]; exact uniq
  have liftLt {i j k l : Int} (e : i=j) (h : j<k) (f : k=l) : i<l := by rw [e,← f];exact h
  have low : above R (A*n*n-B) (A*n*n) := by
    unfold above
    change n*n*(X*z)*(A*n*n-B)*(A*n*n-B) < Z*Z*(A*n*n)*(A*n*n)
    have hu := Int.mul_lt_mul_of_pos_right lower sq
    refine liftLt ?_ hu ?_
    · unfold X; ac_rfl
    · unfold Z; ac_rfl
  have high : above S (A*n*n+B) (A*n*n) := by
    change 4*n*n*D n*(A*n*n+B)*(A*n*n+B) < U n*U n*(A*n*n)*(A*n*n)
    have hu := Int.mul_lt_mul_of_pos_right upper sq
    refine liftLt ?_ hu ?_ <;> ac_rfl
  have result := compare hr hs u hB hBA low high
  have one := down hs (by decide : (0:Int)≤1) (by decide : (0:Int)<1)
    (by omega : 0<A*n*n) (by simp;omega) high
  exact ⟨hZ,one,result.1,result.2.trans eq⟩

theorem maximum {p : Nat} (hp : 5 ≤ p) : exactMaximum p := by
  let n : Int := 2^p
  have f := format (n:=n) hp rfl
  have hn : 0<n := by omega
  intro w
  have upper (z x a s e r b H d L : Int) (h : Run w n z x a s e r b H d L) :=
    transfer hp (n:=n) rfl ((runIff _ hn).mp h).1
  constructor
  · intro z x a s e r b H d L h
    obtain ⟨hZ,_,up,iff⟩ := upper _ _ _ _ _ _ _ _ _ _ h
    have hz := pos_pow h.den
    have hu := pos_pow w.left
    have hv := pos_pow w.right
    have den := Int.mul_pos (Int.mul_pos (Int.mul_pos hn hn) hz) hv
    dsimp only
    rw [unscale w hn hz,identify w hn]
    exact ⟨Int.mul_pos (Int.mul_pos h.pos hu) hu,Int.mul_pos den hv,Int.mul_pos hZ hu,den,up,iff⟩
  · obtain ⟨q,eq,run,_,_⟩ := winner (n:=n) hp rfl
    have grid : (n*n+6*n)%4=0 := by
      have e : n=4*(n/4) := by omega
      rw [e,Int.mul_assoc 4,Int.mul_left_comm 6 4]; omega
    have h := (runIff w hn).mpr ⟨run,grid⟩
    refine ⟨_,_,_,_,_,_,_,h,?_⟩
    rw [unscale w hn (by decide : (0:Int)<1)]
    exact (upper _ _ _ _ _ _ _ _ _ _ h).2.2.2.mpr ⟨rfl,by rw [Int.mul_one]⟩

end Square.RealError
#print axioms Square.RealError.unscale
#print axioms Square.RealError.transfer
#print axioms Square.RealError.maximum
