import CircleVirial

/-! If a radial displacement is missing, it completes the two allowed directions to a basis of the angular kernel. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable (v : Motion m g Q U A F Z)
include v


lemma area_basis (e : ¬Moves g Q Q) :
    (rates Q (Z ∘ U) ×₃ rates Q (Z ∘ (Z ∘ U))) ⋆₃ rates Q Q≠0 := by
  intro t
  obtain ⟨a,b,h⟩ := Jacobi.span t (independent_rates v)
  have x : allowed m g Q (Z ∘ U) := ⟨v.tangent,v.zero⟩
  have y : allowed m g Q (Z ∘ (Z ∘ U)) := ⟨v.second,v.zero_second⟩
  have l := (x.scale a).add (y.scale b)
  apply e
  have w := determined v.triangle (radial_spin m g Q) l.2 (by
    rw [rates_sum,rates_scale,rates_scale,sub_eq_iff_eq_add.mp (sub_eq_zero.mp h),add_comm])
  exact w.symm ▸ l.1

theorem modulo_radial (e : ¬Moves g Q Q) (y : Sphere.spin m g Q X=0) :
    ∃ a : E, allowed m g Q (X-a • Q) := by
  let W := Z ∘ U
  let S := Z ∘ W
  let d := (rates Q W ×₃ rates Q S) ⋆₃ rates Q Q
  let a := (rates Q S ×₃ rates Q Q) ⋆₃ rates Q X
  let b := (rates Q Q ×₃ rates Q W) ⋆₃ rates Q X
  let c := (rates Q W ×₃ rates Q S) ⋆₃ rates Q X
  have h : d≠0 := area_basis v e
  have w : allowed m g Q W := ⟨v.tangent,v.zero⟩
  have s : allowed m g Q S := ⟨v.second,v.zero_second⟩
  have l := (w.scale a).add (s.scale b)
  have j : d • X-c • Q=a • W+b • S := by
    apply determined v.triangle _ l.2
    · rw [rates_sub,rates_scale,rates_scale,rates_sum,rates_scale,rates_scale]
      exact sub_eq_iff_eq_add.mpr (cramer (rates Q W) (rates Q S) (rates Q Q) (rates Q X))
    rw [spinSub,spinScale,spinScale,y,radial_spin,smul_zero,smul_zero,sub_zero]
  refine ⟨c/d,?_⟩
  have r := l.scale d⁻¹
  rw [←j,smul_sub,inv_smul_smul₀ h,smul_smul,inv_mul_eq_div] at r
  exact r

end
end Three.Circle
