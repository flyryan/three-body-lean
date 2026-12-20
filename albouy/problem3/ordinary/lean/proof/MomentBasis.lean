import MomentPair

/-! Orthogonal moment coordinates and their inverse. -/
namespace Three.Moment
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E}


variable (y : Pair m g Q o W R)
include y

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma cross_pair : Sphere.spin m g Q W ⋆₃ Sphere.spin m g Q R=0 := by
  rw [y.quarter,←neg_one_smul E (o ×₃ _),dot_mul,dot_comm,cross_dot_r,mul_zero]

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma norm_pair (i : o ⋆₃ o=1) : Sphere.spin m g Q R ⋆₃ Sphere.spin m g Q R=
    Sphere.spin m g Q W ⋆₃ Sphere.spin m g Q W := by
  rw [y.quarter,←neg_one_smul E (o ×₃ _),mul_dot,dot_mul,cross_sq,
    y.first.perp m g Q,i]
  ring

variable (p : UnitAxis Q o) (w₀ : W≠0)
include p w₀

lemma live_moment : Sphere.spin m g Q W≠0 := fun h => w₀ (detect p y.first h)

lemma volume : (Sphere.spin m g Q W ×₃ Sphere.spin m g Q R) ⋆₃ o≠0 := by
  rw [←dot_cycle,cross_flip _ o,y.cycle p.axis,←neg_one_smul E (Sphere.spin m g Q W),
    dot_mul,neg_one_mul,neg_ne_zero]
  exact (Umbilic.pos (live_moment y p w₀)).ne'

theorem span (a : Vertical o X) :
    ∃ c d : E, X=c • W+d • R := by
  let H := Sphere.spin m g Q W
  let L := Sphere.spin m g Q R
  let J := Sphere.spin m g Q X
  have b : H ⋆₃ H≠0 := (Umbilic.pos (live_moment y p w₀)).ne'
  let c := (H ⋆₃ J)/(H ⋆₃ H)
  let d := (L ⋆₃ J)/(H ⋆₃ H)
  have u : c*(H ⋆₃ H)=H ⋆₃ J := div_mul_cancel₀ _ b
  have v : d*(H ⋆₃ H)=L ⋆₃ J := div_mul_cancel₀ _ b
  refine ⟨c,d,separate (m:=m) (g:=g) p a ((y.first.smul c).add (y.second.smul d)) ?_⟩
  rw [spinSum,spinScale,spinScale]
  apply sub_eq_zero.mp
  apply perp_zero (volume y p w₀)
  · rw [dot_sub,dot_add,dot_mul,dot_mul,cross_pair y,mul_zero,add_zero,u,sub_self]
  · rw [dot_sub,dot_add,dot_mul,dot_mul,dot_comm (Sphere.spin m g Q R) (Sphere.spin m g Q W),
      cross_pair y,mul_zero,zero_add,norm_pair y p.axis,v,sub_self]
  rw [dot_sub,dot_add,dot_mul,dot_mul,a.perp m g Q,y.first.perp m g Q,
    y.second.perp m g Q,mul_zero,mul_zero,zero_add,sub_zero]

end
end Three.Moment
