import ApsisMoveCross

/-! Build a reference velocity from the varying eccentricity and a fixed target bearing. -/
namespace Three.ApsisMove
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Fibre Umbilic Place Hodograph
variable {E : Type} [Field E] {c : ℝ →+* E} {D : E → E} {k R : E}
  {N U A H B n v : V E} {l : Place.Link c c}


def speed (k : E) (H A n : V E) := solve H (A+k • n)

lemma fits (g : H ⋆₃ H≠0) (j : H ⋆₃ A=0) (p : H ⋆₃ n=0) :
    eccentric k n (speed k H A n) H=A := by
  have v : H ⋆₃ (A+k • n)=0 := by rw [dot_add,dot_mul,j,p,mul_zero,add_zero]
  rw [eccentric,speed,right g v,add_sub_cancel_right]

lemma returns (g : H ⋆₃ H≠0) (j : H ⋆₃ v=0) :
    speed k H (eccentric k n v H) n=v := by
  rw [speed,eccentric,sub_add_cancel,left g j]

lemma reference [CharZero E] (a : Hodograph.Motion D k R N U H)
    (g : H ⋆₃ H≠0) (u : n ⋆₃ n=1) (j : H ⋆₃ n=0) (h : D ∘ n=0) :
    Anchor D k N U H n (speed k H (eccentric k N U H) n) := by
  refine ⟨u,j,plane _ _,fun t => (g (by rw [t,zero_dot])).elim,?_,h,?_⟩
  · symm
    apply fits g _ j
    rw [eccentric,dot_sub,dot_comm H (U ×₃ H),cross_dot_r,dot_mul,a.normal,mul_zero,sub_zero]
  apply derivative a.law g a.constant
  rw [dif_add a.law,dif_smul a.law,a.kept_vector,a.parameter,h,
    zero_smul,smul_zero,zero_add,zero_add]

end
end Three.ApsisMove
