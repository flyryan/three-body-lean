import CircleRates

/-! Under a side-length identity, any horizontal representative of a tangent change of side lengths is itself tangent. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable (v : Motion m g Q U A F Z)
include v


lemma independent_rates : rates Q (Z ∘ U) ×₃ rates Q (Z ∘ (Z ∘ U))≠0 := by
  have k : rates Q (Z ∘ U)≠0 := fun i =>
    v.active (Rigidity.stationary v.triangle v.zero (rates_zero.mp i))
  intro i
  obtain ⟨a,j⟩ := Symmetry.Gram.Coordinates.proportional i (Umbilic.pos k).ne'
  apply v.independent a
  apply determined v.triangle v.zero_second
  · rw [spinScale,v.zero,smul_zero]
  rw [rates_scale,j]

lemma same_rates (c : constrained g Q) (u : Moves g Q X) :
    ∃ Y, allowed m g Q Y ∧ rates Q X=rates Q Y := by
  have t := c _ _ _ v.tangent v.second u
  obtain ⟨a,b,h⟩ := Jacobi.span t (independent_rates v)
  have x : allowed m g Q (Z ∘ U) := ⟨v.tangent,v.zero⟩
  have y : allowed m g Q (Z ∘ (Z ∘ U)) := ⟨v.second,v.zero_second⟩
  refine ⟨_,(x.scale a).add (y.scale b),?_⟩
  rw [rates_sum,rates_scale,rates_scale,sub_eq_iff_eq_add.mp (sub_eq_zero.mp h),add_comm]

lemma promote (c : constrained g Q) (u : Moves g Q X)
    (l : Sphere.spin m g Q Y=0) (j : rates Q Y=rates Q X) :
    Moves g Q Y := by
  obtain ⟨W,y,t⟩ := same_rates v c u
  rw [determined v.triangle l y.2 (j.trans t)]
  exact y.1

omit v in
lemma rate_pairing (q : Ruler.x Q ×₃ Ruler.y Q≠0)
    (l : Sphere.spin m g Q X=0) (t : rates Q W=0) : Oval.weight m g X W=0 := by
  obtain ⟨f,rfl⟩ := represent q l
  have y := rates_zero.mp t
  rw [Rigidity.pairing,y,y,y]
  ring

lemma no_work (c : constrained g Q) (e : Split m g Q U R H) : rates Q R=0 := by
  have u : Moves g Q R := by
    simpa only [e.sum,add_sub_cancel_right] using v.velocity.sub e.tangent.1
  obtain ⟨Y,l,k⟩ := same_rates v c u
  have t := rate_pairing v.triangle l.2 (show rates Q (R-Y)=0 by rw [rates_sub,k,sub_self])
  rw [Oval.sym,minus,e.perpendicular Y l,zero_sub,neg_eq_zero] at t
  have y : Y=0 := by
    by_contra b
    exact (Oval.positive m g b).ne' t
  rw [k,y]
  exact rates_zero.mpr fun i => by
    rw [show B i (0:Idx → E)=0 from Axial.zero_axis i false,dot_zero]

end
end Three.Circle
