import StretchFinal

/-! A point with negative remaining squared speed and still transcendental first coordinate. No Archimedean hypothesis is required. -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {E : Type} [Field E] {Z : E → E} {x y u v a c k : E}


lemma fixDiv (d : Law Z) (p : Z a=0) (q : Z c=0) : Z (a/c)=0 := by
  by_cases l : c=0
  · rw [l,div_zero,d.zero]
  have e := congrArg Z (div_mul_cancel₀ a l)
  rw [prodD d,p,q,mul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_right l

lemma first [CharZero E] (d : Law Z) (p : Z a=0) (q : Z c=0)
    (e : y*y=a-c*(x*x)) (n : Z x≠0 ∨ Z y≠0) : Z x≠0 := by
  intro i
  have j := n.resolve_left (not_not.mpr i)
  have b : y≠0 := fun h => j (by rw [h,d.zero])
  have h := congrArg Z e
  rw [prodD d,d.sub,prodD d,prodD d,i,p,q] at h
  apply mul_ne_zero (mul_ne_zero two_ne_zero b) j
  linear_combination h

lemma outside [LinearOrder E] [IsStrictOrderedRing E] (d : Law Z)
    (p : Z a=0) (q : Z c=0) (s : 0<c) (n : Z x≠0) :
    ∃ z, Z z≠0 ∧ a-c*(z*z)<0 := by
  let u := a/c+1
  have v : Z u=0 := by rw [show u=a/c+1 from rfl,d.add,fixDiv d p q,d.one,add_zero]
  have r : a/c<u*u := by
    dsimp only [u]
    nlinarith [_root_.sq_nonneg (a/c+1/2)]
  have l (z : E) (h : u*u≤z*z) : a-c*(z*z)<0 := by
    have w := (div_lt_iff₀ s).mp (r.trans_le h)
    rw [mul_comm c]
    exact sub_neg.mpr w
  rcases le_total 0 (x*u) with g|g
  · exact ⟨x+u,by rw [d.add,v,add_zero];exact n,l _ (by nlinarith [_root_.sq_nonneg x])⟩
  exact ⟨x-u,by rw [d.sub,v,sub_zero];exact n,l _ (by nlinarith [_root_.sq_nonneg x])⟩

end
end Three.Oval
