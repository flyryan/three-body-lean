import ApsisCircleFree

/-! A rational chord parameter on a fixed circle in the plane normal to the angular vector. -/
namespace Three.ApsisCircle
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Filter Polynomial
variable {E : Type} [Field E] {c : ℝ →+* E} {x : E} {U : Ultrafilter State}


open Hodograph

theorem parameter [LinearOrder E] [IsStrictOrderedRing E] {A B H : V E}
    (n : H≠0) (p : A+B≠0) (h : H ⋆₃ A=0) (j : H ⋆₃ B=0)
    (e : A ⋆₃ A=B ⋆₃ B) :
    ∃ s : E, (1+s^2*(H ⋆₃ H)) • A = Hodograph.resolvent 1 s H (Hodograph.resolvent 1 s H B) := by
  have t : ((A+B) ×₃ H) ×₃ (A-B) = 0 := by
    rw [cross_double,sub_dot,dot_add,dot_add,dot_comm B A,e,add_comm (B ⋆₃ B) (A ⋆₃ B),
      sub_self,dot_comm (A-B) H,dot_sub,h,j,sub_self,zero_smul,zero_smul,sub_self]
  have z : (A+B) ×₃ H ≠ 0 := by
    intro o
    have f := cross_double (A+B) H H
    rw [o,zero_cross,dot_add,h,j,add_zero,zero_smul,zero_sub,eq_comm,neg_eq_zero] at f
    exact (smul_ne_zero (Umbilic.pos n).ne' p) f
  obtain ⟨s,b⟩ := Symmetry.Gram.Coordinates.proportional t (Umbilic.pos z).ne'
  have c' : (1:E) • A - s • (A ×₃ H)=Hodograph.resolvent 1 s H B := by
    rw [sum_cross,smul_add] at b
    rw [Hodograph.resolvent,one_smul,one_smul]
    funext i
    have d := congrFun b i
    simp only [Pi.sub_apply,Pi.add_apply] at d ⊢
    linear_combination d
  refine ⟨s,?_⟩
  rw [←c',Hodograph.inverse h,one_pow]

end
end Three.ApsisCircle
