import CircleAxis

/-! If the angular momentum has a nonzero normal component, the rotation at the center has one too. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable {n o p : V E}


def pole (Q : Idx → E) := Ruler.x Q ×₃ Ruler.y Q
def across (m : Data) (g : ℝ →+* E) (Q U : Idx → E) :=
  pole Q ⋆₃ Sphere.spin m g Q U≠0

lemma in_plane (Q : Idx → E) : Sphere.Flat (pole Q) Q :=
  ⟨cross_dot_l _ _,cross_dot_r _ _⟩

lemma axis_component (e : Split m g Q U R H) (r : R=rotor o Q) (h : across m g Q U) :
    o ⋆₃ pole Q≠0 := by
  unfold across at h
  rw [e.sum,spinSum,e.tangent.2,add_zero,r,spin_normal _ _ (in_plane Q)] at h
  exact right_ne_zero_of_mul h

lemma tangency (d : Delta g D) (y : D ∘ Q=Y) (p : Sphere.Flat (pole Q) Y)
    (a : Moves g Q (D ∘ rotor o Q)) (l : pole Q ⋆₃ pole Q≠0)
    (t : o ⋆₃ pole Q≠0) :
    ∃ X, Moves g Q X ∧ rates Q X=rates Q (rotor (pole Q) Y) := by
  rw [rotor_change d.law,y] at a
  let u := (o ⋆₃ pole Q)/(pole Q ⋆₃ pole Q)
  refine ⟨_,a.scale u⁻¹,?_⟩
  rw [rates_scale,rates_sum,frozen,zero_add,rotor_rate l (in_plane Q) p o]
  exact inv_smul_smul₀ (div_ne_zero t l) _

end
end Three.Circle
