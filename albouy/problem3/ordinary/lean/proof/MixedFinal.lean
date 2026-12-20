import MixedSecond

/-! Uniform horizontal curvature and its mixed pairing with the physical velocity. -/
namespace Three.Mixed
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y R H C P N V₁ : Idx → E}
  {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E} {k : E}


def Horizontal (m : Data) (g : ℝ →+* E) (Q N : Idx → E) (k : E) :=
  ∀ {D}, Delta g D → Sphere.spin m g Q (D ∘ Q)=0 → tests m g Q (D ∘ N) (D ∘ Q) k

structure Curvature (m : Data) (g : ℝ →+* E) (Q U N : Idx → E) (k : E) : Prop where
  basic : k∈FrameLaw.base g Q
  horizontal : Horizontal m g Q N k
  mixed : ∀ {D}, Delta g D → Sphere.spin m g Q (D ∘ Q)=0 →
    Oval.weight m g (D ∘ N) U=k*Oval.weight m g (D ∘ Q) U

section
variable (v : Motion m g Q U A F Z) (n : FullNormal.Normal m g Q N)
include v n

lemma basic (e : Horizontal m g Q N k) : k∈FrameLaw.base g Q := by
  intro J j a
  let L := bracket Z F
  have l : Delta g L := v.vertical.br v.flow
  have x : L ∘ Q=Z ∘ U := v.direction
  have y : allowed m g Q (L ∘ Q) := by rw [x];exact ⟨v.tangent,v.zero⟩
  have b := y.vertical j a
  have m₁ := (n.station l j a).1
  have m₂ := (n.station l j a).2
  have h := e (j.br l) (by rw [m₂];exact b.2) _ y
  rw [m₁,m₂] at h
  have p := congrArg J (e l y.2 _ y)
  rw [metric_rate m j,prodD j.law,metric_rate m j,h,e l y.2 _ b] at p
  apply mul_right_cancel₀ (Oval.positive m g (show L ∘ Q≠0 by rw [x];exact v.active)).ne'
  linear_combination -p

theorem curvature : ∃ k, Curvature m g Q U N k := by
  obtain ⟨k,y,z⟩ := first v n
  have e : Horizontal m g Q N k := fun d q => horizontal v n z d q
  refine ⟨k,basic v n e,e,?_⟩
  intro D d j
  have r := n.exchange d v.flow
  rw [v.q,y _ ⟨⟨_,d,rfl⟩,j⟩,Oval.sym m g U] at r
  exact r

end

end
end Three.Mixed
