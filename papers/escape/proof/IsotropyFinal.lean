import IsotropyRates

/-! A circular moment pair cannot persist on a full position hypersurface. -/
namespace Three.Isotropy
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.Moment
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e : E} {l h j w : V E} {V₁ V₂ : Idx → E}


theorem impossible (p : UnitAxis Q o) (n₀ : FullNormal.Normal m g Q N)
    (y : Moment.Pair m g Q o W R)
    (e : Oval.weight m g W W=Oval.weight m g R R) (z : Oval.weight m g W R=0) :
    W=0 := by
  by_contra w₀
  obtain ⟨a,D,d,q⟩ := n₀.reduce (rotor (Sphere.spin m g Q W) W)
  have b := p.stationary d (by rw [q];exact (planar_stretch y.first _).diff (flat_scale p.plane a))
  have j := cancel y p w₀ e z d b
  have h := congrArg D (norm_pair y p.axis)
  have i := y.first.perp m g Q
  rw [moment_size m d p.axis y.second i q,moment_size m d p.axis y.first i q,z,
    norm_pair y p.axis,j] at h
  have v := (Oval.positive m g w₀).ne'
  have u := (Umbilic.pos (live_moment y p w₀)).ne'
  apply mul_ne_zero (show (2:E)≠0 by norm_num) (mul_ne_zero v u)
  linear_combination h

theorem perpendicular_normal (p : UnitAxis Q o) (n₀ : FullNormal.Normal m g Q N)
    (d : Delta g T) (q : T ∘ Q=rotor o Q) (a : W=AxesPlane.along o N)
    (e : Oval.weight m g W W=Oval.weight m g (T ∘ W) (T ∘ W))
    (z : Oval.weight m g W (T ∘ W)=0) : W=0 := by
  have u := p.stationary d (by rw [q];exact planar _ _)
  have y : Moment.Pair m g Q o W (T ∘ W) := by
    rw [a]
    exact Moment.pair d q u (vert p.axis N)
      (fixed_projection d p.plane u (normal_spin p n₀ d q))
  exact impossible p n₀ y e z

end
end Three.Isotropy
