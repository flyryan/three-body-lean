module

public import ThreeBody.SpaceEdgeForce

/-! # Each ordinary edge obeys a central force plus one common shift -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

variable {M : Masses} {p : Phase} {e a t k : ℝ} {z : ℝ → Phase}

lemma Valid.balance₁ (H : Valid M e p) (hv : 0 < vol p) :
    r₁ p ^ 2 * (A₁ M e p + (α₁ M * r₂ p * r₃ p)/2 * ‖P₁ p‖^2 + ⟪P₁ p,D₁ M p⟫) =
      c₁ M * vol p := by
  have he := H.energy
  simp only [K,A₁,D₁,d₁,H.w₁_sq hv,b₁_eq,b₂_eq,b₃_eq,vol,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (P₁ p) (P₃ p)] at he ⊢
  linear_combination r₁ p * he

lemma Valid.P₁_deriv (H : Valid M e (z t)) (hv : 0 < vol (z t))
    (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => P₁ (z s))
      (k • ((-c₁ M*vol (z t)) • pull (Q (z t).1.1) - delta M e (z t))) t := by
  have hf : ⟪J (z t).1.1,(z t).2.1⟫ = 0 :=
    congrArg (fun x : Bodies ℝ => x.1) H.horizontal
  exact P_flow (u := fun s => (z s).1.1) (w := fun s => (z s).2.1) (k := k)
    (h := α₁ M * r₂ (z t) * r₃ (z t)) (A := A₁ M e (z t))
    (c := c₁ M) (vol := vol (z t)) (D := D₁ M (z t)) (d := delta M e (z t))
    ((vol_pos _).mp hv).1 hf (H.balance₁ hv) (flow₁ hz).1 (flow₁ hz).2

lemma Valid.balance₂ (H : Valid M e p) (hv : 0 < vol p) :
    r₂ p ^ 2 * (A₂ M e p + (α₂ M * r₃ p * r₁ p)/2 * ‖P₂ p‖^2 + ⟪P₂ p,D₂ M p⟫) =
      c₂ M * vol p := by
  have he := H.energy
  simp only [K,A₂,D₂,d₂,H.w₂_sq hv,b₂_eq,b₃_eq,b₁_eq,vol,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (P₂ p) (P₁ p)] at he ⊢
  linear_combination r₂ p * he

lemma Valid.P₂_deriv (H : Valid M e (z t)) (hv : 0 < vol (z t))
    (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => P₂ (z s))
      (k • ((-c₂ M*vol (z t)) • pull (Q (z t).1.2.1) - delta M e (z t))) t := by
  have hf : ⟪J (z t).1.2.1,(z t).2.2.1⟫ = 0 :=
    congrArg (fun x : Bodies ℝ => x.2.1) H.horizontal
  exact P_flow (u := fun s => (z s).1.2.1) (w := fun s => (z s).2.2.1) (k := k)
    (h := α₂ M * r₃ (z t) * r₁ (z t)) (A := A₂ M e (z t))
    (c := c₂ M) (vol := vol (z t)) (D := D₂ M (z t)) (d := delta M e (z t))
    ((vol_pos _).mp hv).2.1 hf (H.balance₂ hv) (flow₂ hz).1 (flow₂ hz).2

lemma Valid.balance₃ (H : Valid M e p) (hv : 0 < vol p) :
    r₃ p ^ 2 * (A₃ M e p + (α₃ M * r₁ p * r₂ p)/2 * ‖P₃ p‖^2 + ⟪P₃ p,D₃ M p⟫) =
      c₃ M * vol p := by
  have he := H.energy
  simp only [K,A₃,D₃,d₃,H.w₃_sq hv,b₃_eq,b₁_eq,b₂_eq,vol,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm (P₃ p) (P₂ p)] at he ⊢
  linear_combination r₃ p * he

lemma Valid.P₃_deriv (H : Valid M e (z t)) (hv : 0 < vol (z t))
    (hz : HasDerivAt z (k • field M e (z t)) t) :
    HasDerivAt (fun s => P₃ (z s))
      (k • ((-c₃ M*vol (z t)) • pull (Q (z t).1.2.2) - delta M e (z t))) t := by
  have hf : ⟪J (z t).1.2.2,(z t).2.2.2⟫ = 0 :=
    congrArg (fun x : Bodies ℝ => x.2.2) H.horizontal
  exact P_flow (u := fun s => (z s).1.2.2) (w := fun s => (z s).2.2.2) (k := k)
    (h := α₃ M * r₁ (z t) * r₂ (z t)) (A := A₃ M e (z t))
    (c := c₃ M) (vol := vol (z t)) (D := D₃ M (z t)) (d := delta M e (z t))
    ((vol_pos _).mp hv).2.2 hf (H.balance₃ hv) (flow₃ hz).1 (flow₃ hz).2


end ThreeBody.Space
