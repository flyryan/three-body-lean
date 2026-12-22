import MixedFirst

/-! Vertical differentiation identifies the entire horizontal quadratic form. -/
namespace Three.Mixed
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y R H C P N V₁ : Idx → E}
  {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E} {k : E}

variable (v : Motion m g Q U A F Z) (n : FullNormal.Normal m g Q N)
include v n

lemma second_position :
    bracket Z (bracket Z F) ∘ Q=Z ∘ (Z ∘ U) := by
  rw [(n.station (v.vertical.br v.flow) v.vertical v.fixed).2,v.direction]

lemma correction (e : tests m g Q (bracket Z F ∘ N) (Z ∘ U) k)
    (d : allowed m g Q Y) :
    Oval.weight m g (bracket Z (bracket Z F) ∘ N) Y=
    Z k*Oval.weight m g (Z ∘ U) Y+k*Oval.weight m g (Z ∘ (Z ∘ U)) Y := by
  have i := congrArg Z (e Y d)
  rw [metric_rate m v.vertical,prodD v.vertical.law,metric_rate m v.vertical,
    e _ (d.vertical v.vertical v.fixed)] at i
  rw [(n.station (v.vertical.br v.flow) v.vertical v.fixed).1]
  linear_combination i

lemma coefficient (e : tests m g Q (bracket Z F ∘ N) (Z ∘ U) k) : Z k=0 := by
  have b := n.exchange (v.vertical.br (v.vertical.br v.flow)) (v.vertical.br v.flow)
  rw [v.direction,second_position v n,e _ ⟨v.second,v.zero_second⟩,
    correction v n e ⟨v.tangent,v.zero⟩,Oval.sym m g (Z ∘ (Z ∘ U))] at b
  apply mul_right_cancel₀ (Oval.positive m g v.active).ne'
  linear_combination b

lemma second (e : tests m g Q (bracket Z F ∘ N) (Z ∘ U) k) :
    tests m g Q (bracket Z (bracket Z F) ∘ N) (Z ∘ (Z ∘ U)) k := by
  intro Y y
  rw [correction v n e y,coefficient v n e,zero_mul,zero_add]

lemma horizontal (e : tests m g Q (bracket Z F ∘ N) (Z ∘ U) k)
    (d : Delta g D) (q : Sphere.spin m g Q (D ∘ Q)=0) :
    tests m g Q (D ∘ N) (D ∘ Q) k := by
  have h : allowed m g Q (D ∘ Q) := ⟨⟨D,d,rfl⟩,q⟩
  apply extend v n
  · rw [←v.direction,n.exchange d (v.vertical.br v.flow),e _ h,v.direction,Oval.sym m g (Z ∘ U)]
  rw [←second_position v n,n.exchange d (v.vertical.br (v.vertical.br v.flow)),
    second v n e _ h,second_position v n,Oval.sym m g (Z ∘ (Z ∘ U))]

end
end Three.Mixed
