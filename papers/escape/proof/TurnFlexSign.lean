import TurnFlexConstants

/-! The two rotation axes give nonzero signed coefficients. -/
namespace Three.TurnFlex
noncomputable section
open TurnMotion LineField ZPlane LogPole LinePole IsoConic IsoRatio
variable {E : Type*} [Field E] [CharZero E] {F W : E → E} {x y u v d α β γ P Q I k j T : E}


variable {K : Type*} [Field K] {ι : K →+* E}

omit [CharZero E] in
theorem signed_choice (m : Orbit F x y u v d α β γ P Q)
    (lift : ∀ a, F a=0 → ∃ r, ι r=a)
    (axis : P=0 ∨ Q=0) (active : P≠0 ∨ Q≠0) :
    ∃ σ B : K, Spin P Q (ι σ) (ι B) ∧ (σ= -1 ∨ σ=1) ∧ B≠0 := by
  rcases axis with p|q
  · obtain ⟨b,g⟩:=lift Q m.qx
    exact ⟨1,b,.inr ⟨p,map_one ι,g⟩,.inr rfl,
      (map_ne_zero_iff _ ι.injective).mp (g.trans_ne (active.resolve_left (not_not.mpr p)))⟩
  obtain ⟨b,g⟩:=lift P m.px
  have r := active.resolve_right (not_not.mpr q)
  exact ⟨-1,-b,.inl ⟨q,by rw [map_neg,map_one],by rw [map_neg,g]⟩,
    .inl rfl,neg_ne_zero.mpr ((map_ne_zero_iff _ ι.injective).mp (g.trans_ne r))⟩

end
end Three.TurnFlex
