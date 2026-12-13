module

public import ThreeBody.SpaceContactData
public import ThreeBody.SpaceRayLimit

/-! # Existence of a binary lift at any prescribed energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

theorem lift_contact₁ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E)
    (hx : X.1 = X.2.1) (hy : X.2.1 ≠ X.2.2) (hd : ‖d‖ = 1) :
    ∃ p, Valid M e p ∧ 0 < R p ∧ r₁ p = 0 ∧ pos M p = centered M X ∧
      (vel M p).2.2 = v ∧ ray p.2.1 = d := by
  obtain ⟨w,hw,hr⟩ := ray_root (α₁_pos M) (c₁_pos M) hd
  obtain ⟨u,y,h₂,h₃,hu,hy',he⟩ := opposite_roots hx hy
  let b := (M.m₃/2) • v
  let p : Phase := ((0,u,y),w,canon u b,canon y (-b))
  have h₁ : Q (0:U) = X.2.1 - X.1 := by rw [hx,sub_self,Q_zero]
  have hz : r₁ p = 0 := (r₁_eq p).mpr rfl
  have hp : 0 < R p := by
    have hj : 0 < r₂ p := hu
    have hk : 0 < r₃ p := hy'
    rw [R,hz]
    positivity
  refine ⟨p,⟨?_,closed_of_gaps (p := p) (q := X) h₁ h₂ h₃,?_,?_⟩,hp,hz,
    position_of_gaps (p := p) M h₁ h₃,?_,hr⟩
  · have h₀ : d₁ M p = 0 := hw
    rw [K_at₁ M e hz,h₀,mul_zero]
  · simp only [fiber,p,zero_fiber,canon_horizontal]
    rfl
  · simp only [gauge,b₁,b₂,b₃,p,zero_B,canon_B,he]
    module
  · change M.m₃⁻¹ • (P u (canon u b) - P y (canon y (-b))) = v
    rw [canon_P hu,canon_P hy']
    exact outside_pair M.h₃ v

theorem lift_contact₂ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E)
    (hx : X.2.1 = X.2.2) (hy : X.2.2 ≠ X.1) (hd : ‖d‖ = 1) :
    ∃ p, Valid M e p ∧ 0 < R p ∧ r₂ p = 0 ∧ pos M p = centered M X ∧
      (vel M p).1 = v ∧ ray p.2.2.1 = d := by
  obtain ⟨w,hw,hr⟩ := ray_root (α₂_pos M) (c₂_pos M) hd
  obtain ⟨u,y,h₃,h₁,hu,hy',he⟩ := opposite_roots hx hy
  let b := (M.m₁/2) • v
  let p : Phase := ((y,0,u),canon y (-b),w,canon u b)
  have h₂ : Q (0:U) = X.2.2 - X.2.1 := by rw [hx,sub_self,Q_zero]
  have hz : r₂ p = 0 := (r₂_eq p).mpr rfl
  have hp : 0 < R p := by
    have hj : 0 < r₃ p := hu
    have hk : 0 < r₁ p := hy'
    rw [R,hz]
    positivity
  refine ⟨p,⟨?_,closed_of_gaps (p := p) (q := X) h₁ h₂ h₃,?_,?_⟩,hp,hz,
    position_of_gaps (p := p) M h₁ h₃,?_,hr⟩
  · have h₀ : d₂ M p = 0 := hw
    rw [K_at₂ M e hz,h₀,mul_zero]
  · simp only [fiber,p,zero_fiber,canon_horizontal]
    rfl
  · simp only [gauge,b₁,b₂,b₃,p,zero_B,canon_B,he]
    module
  · change M.m₁⁻¹ • (P u (canon u b) - P y (canon y (-b))) = v
    rw [canon_P hu,canon_P hy']
    exact outside_pair M.h₁ v

theorem lift_contact₃ (M : Masses) (e : ℝ) (X : Bodies E) (v d : E)
    (hx : X.2.2 = X.1) (hy : X.1 ≠ X.2.1) (hd : ‖d‖ = 1) :
    ∃ p, Valid M e p ∧ 0 < R p ∧ r₃ p = 0 ∧ pos M p = centered M X ∧
      (vel M p).2.1 = v ∧ ray p.2.2.2 = d := by
  obtain ⟨w,hw,hr⟩ := ray_root (α₃_pos M) (c₃_pos M) hd
  obtain ⟨u,y,h₁,h₂,hu,hy',he⟩ := opposite_roots hx hy
  let b := (M.m₂/2) • v
  let p : Phase := ((u,y,0),canon u b,canon y (-b),w)
  have h₃ : Q (0:U) = X.1 - X.2.2 := by rw [hx,sub_self,Q_zero]
  have hz : r₃ p = 0 := (r₃_eq p).mpr rfl
  have hp : 0 < R p := by
    have hj : 0 < r₁ p := hu
    have hk : 0 < r₂ p := hy'
    rw [R,hz]
    positivity
  refine ⟨p,⟨?_,closed_of_gaps (p := p) (q := X) h₁ h₂ h₃,?_,?_⟩,hp,hz,
    position_of_gaps (p := p) M h₁ h₃,?_,hr⟩
  · have h₀ : d₃ M p = 0 := hw
    rw [K_at₃ M e hz,h₀,mul_zero]
  · simp only [fiber,p,zero_fiber,canon_horizontal]
    rfl
  · simp only [gauge,b₁,b₂,b₃,p,zero_B,canon_B,he]
    module
  · change M.m₂⁻¹ • (P u (canon u b) - P y (canon y (-b))) = v
    rw [canon_P hu,canon_P hy']
    exact outside_pair M.h₂ v


end ThreeBody.Space
