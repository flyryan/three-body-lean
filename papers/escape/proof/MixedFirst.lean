import FullNormalFinal

/-! The first two pairings and the mixed coefficient. -/
namespace Three.Mixed
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque _root_.Three.FullNormal
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A W X Y R H C P N V₁ : Idx → E}
  {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {φ : Phase →+* E} {k : E}

variable (v : Motion m g Q U A F Z) (n : FullNormal.Normal m g Q N)
include v n

def tests (m : Data) (g : ℝ →+* E) (Q W Y : Idx → E) (k : E) :=
  ∀ R, allowed m g Q R → Oval.weight m g W R=k*Oval.weight m g Y R

lemma initial : Oval.weight m g (F ∘ N) (Z ∘ U)=0 := by
  have w := congrArg F (n.orthogonal v.tangent)
  rwa [metric_rate m v.flow,n.orthogonal v.transported,add_zero,v.flow.law.zero] at w

lemma interchanged :
    Oval.weight m g (Z ∘ (Z ∘ (F ∘ N))) (Z ∘ U)=
    Oval.weight m g (Z ∘ (F ∘ N)) (Z ∘ (Z ∘ U)) := by
  have k := v.vertical.br v.flow
  have b := n.station v.flow v.vertical v.fixed
  have j := n.station k v.vertical v.fixed
  have e := n.exchange (v.vertical.br k) k
  rw [j.1,j.2,b.1,v.direction] at e
  exact e

lemma span (y : allowed m g Q Y) : ∃ a b : E, Y=a • (Z ∘ U)+b • (Z ∘ (Z ∘ U)) :=
  Dilation.pair v.triangle n.narrow v.zero v.zero_second v.tangent v.second
    v.active v.independent y.2 y.1

lemma extend (q : Oval.weight m g P (Z ∘ U)=k*Oval.weight m g W (Z ∘ U))
    (r : Oval.weight m g P (Z ∘ (Z ∘ U))=k*Oval.weight m g W (Z ∘ (Z ∘ U))) :
    tests m g Q P W k := by
  intro Y y
  obtain ⟨a,b,e⟩ := span v n y
  rw [e,right_add,right_add,right_coeff,right_coeff,right_coeff,right_coeff,q,r]
  ring

theorem first : ∃ k, tests m g Q (F ∘ N) U k ∧
    tests m g Q (bracket Z F ∘ N) (Z ∘ U) k := by
  have a := twice_zero v.vertical v.energy
  have z : Oval.weight m g U (Z ∘ (Z ∘ U))≠0 := by
    intro e
    rw [e,add_zero] at a
    exact (Oval.positive m g v.active).ne' a
  have j : allowed m g Q (Z ∘ (Z ∘ U)) := ⟨v.second,v.zero_second⟩
  let k := Oval.weight m g (F ∘ N) (Z ∘ (Z ∘ U))/Oval.weight m g U (Z ∘ (Z ∘ U))
  have e : Oval.weight m g (F ∘ N) (Z ∘ (Z ∘ U))=k*Oval.weight m g U (Z ∘ (Z ∘ U)) :=
    (div_mul_cancel₀ _ z).symm
  refine ⟨k,extend v n (by rw [initial v n,v.energy,mul_zero]) e,?_⟩
  obtain ⟨b,c⟩ := match_pair v.vertical (initial v n) (interchanged v n) v.energy rfl
    e (span v n (j.vertical v.vertical v.fixed))
  rw [(n.station v.flow v.vertical v.fixed).1]
  exact extend v n b c

end
end Three.Mixed
