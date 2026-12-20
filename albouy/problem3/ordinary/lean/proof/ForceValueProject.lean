import ForceValueBalance

/-! Use a linear retraction onto any subfield. -/
namespace Three.ForceValue
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal _root_.Three.FrameLaw _root_.Three.AxesPlane _root_.Three.Slice _root_.Three.SliceRates _root_.Three.AxisChange _root_.Three.SpinSlice
variable {E : Type} [Field E]
  {m : Data} {g : ℝ →+* E} {D F Z J K : E → E} {a b k x s z c r : E}
  {Q U A W X Y H R N P B t : Idx → E} {o n : V E} {I : E} {L M T : E → E} {d e μ h₁ : E}
  {H₀ : Subfield E} {ψ : RealPhase.Data.Restriction.R →+* E} {p : RealPhase.Data.Restriction.R}


def InField (K : Subfield E) {ι : Type} (v : ι → E) := ∀ i, v i∈K

structure Retraction (H₀ : Subfield E) (π : E →+ E) : Prop where
  image : ∀ u, π u∈H₀
  fixed : ∀ {u}, u∈H₀ → π u=u
  times : ∀ {u}, u∈H₀ → ∀ v, π (u*v)=u*π v

theorem project (H₀ : Subfield E) : ∃ π, Retraction H₀ π := by
  obtain ⟨f,h⟩ := Module.Projective.exists_dual_eq_one H₀ (one_ne_zero : (1:E)≠0)
  let π : E →+ E := H₀.subtype.toAddMonoidHom.comp f.toAddMonoidHom
  have q {u} (i : u∈H₀) (v) : π (u*v)=u*π v :=
    congrArg Subtype.val (f.map_smul (⟨u,i⟩:H₀) v)
  refine ⟨π,fun v => (f v).property,?_,q⟩
  intro u i
  have e : π 1=1 := congrArg Subtype.val h
  have b := q i 1
  rwa [mul_one,e,mul_one] at b

variable {π : E →+ E} (p₀ : Retraction H₀ π)
include p₀

lemma Retraction.apply {ι : Type} {v : ι → E} (v₀ : InField H₀ v) : π ∘ v=v :=
  funext fun i => p₀.fixed (v₀ i)

lemma Retraction.cross (j : InField H₀ n) (o : V E) :
    π ∘ (n ×₃ o)=n ×₃ (π ∘ o) := by
  funext i
  fin_cases i <;> simp [Three.cross,p₀.times (j _)]

lemma Retraction.spin (q : InField H₀ Q) (c : InField H₀ g) (m : Data) (U : Idx → E) :
    π ∘ Sphere.spin m g Q U=Sphere.spin m g Q (π ∘ U) := by
  have x : InField H₀ (Ruler.x Q) := fun i => q (.inl i)
  have y : InField H₀ (Ruler.y Q) := fun i => q (.inr i)
  have z : InField H₀ (Ruler.x Q+Ruler.y Q) := fun i => H₀.add_mem (x i) (y i)
  have add (a b : V E) : π ∘ (a+b)=π ∘ a+π ∘ b := funext fun _ => map_add π _ _
  have scale (a) (b : V E) : π ∘ (g a • b)=g a • (π ∘ b) := funext fun _ => p₀.times (c _) _
  simp only [Sphere.spin,Ruler.rot,add,scale,p₀.cross x,p₀.cross y,p₀.cross z]
  rfl

end
end Three.ForceValue
