import TurnLiftFinal

/-! Lifting the two force coefficients and the conserved energy. -/
namespace Three.TurnFlex
noncomputable section
open TurnMotion LineField ZPlane LogPole LinePole IsoConic IsoRatio
variable {E : Type*} [Field E] [CharZero E] {F W : E → E} {x y u v d α β γ P Q I k j T : E}


variable {K : Type*} [Field K] {ι : K →+* E}

theorem fixed (m : Orbit F x y u v d α β γ P Q) :
    F (TurnMotion.energy x y u v d α β P Q / 2)=0 := by
  rw [quotient m.law (by norm_num : (2:E)≠0),TurnMotion.conserved m,LineWall.digit m.law]
  ring

theorem available [IsAlgClosed K] (m : Orbit F x y u v d α β γ P Q)
    (lift : ∀ a, F a=0 → ∃ r, ι r=a)
    (na : α≠0) (nb : β≠0) (ng : γ≠0) (ns : γ-1≠0) :
    ∃ a b c h r s : K, IsoParameters.Shape b c ∧
      IsoConic.Frame (ι a) (ι b) (ι c) ∧ (ι b)^2=γ ∧
      ι h=TurnMotion.energy x y u v d α β P Q/2 ∧ ι r=α ∧
      ι s=eta (ι a) (ι b) (ι c) α (β/α) ∧ r≠0 ∧ s≠0 := by
  obtain ⟨g,gg⟩:=lift γ m.gx
  have n : g≠0 := (map_ne_zero_iff _ ι.injective).mp (gg.trans_ne ng)
  have m₀ : g-1≠0 := by
    apply (map_ne_zero_iff _ ι.injective).mp
    rw [map_sub,map_one,gg]
    exact ns
  obtain ⟨a,b,c,bc,j,t⟩:=IsoFlex.choose (ι:=ι) n m₀
  obtain ⟨h,hh⟩:=lift _ (fixed m)
  obtain ⟨r,rr⟩:=lift α m.ax
  obtain ⟨p,pp⟩:=lift β m.bx
  let s:=eta a b c r (p/r)
  have ss : ι s=eta (ι a) (ι b) (ι c) α (β/α) := by
    simp only [s,eta,map_div₀,map_mul,map_neg,rr,pp]
  have η : eta (ι a) (ι b) (ι c) α (β/α) ≠0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr j.ne) j.nj) na)
      (div_ne_zero nb na)) j.nk
  exact ⟨a,b,c,h,r,s,bc,j,t.trans gg,hh,rr,ss,
    (map_ne_zero_iff _ ι.injective).mp (rr.trans_ne na),
    (map_ne_zero_iff _ ι.injective).mp (ss.trans_ne η)⟩

end
end Three.TurnFlex
