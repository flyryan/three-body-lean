module

public import Rotor.Area

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

lemma blade_nonzero (j : area e d x y ≠ 0) : blade e d x ≠ 0 := by
  intro H
  exact j (by rw [area,H,zero_dotProduct])

lemma rotor_product : blade e d x ⨯₃ blade e d y = area e d x y • d := by
  change blade e d x ⨯₃ (d ⨯₃ edge e y) = (blade e d x ⬝ᵥ edge e y) • d
  rw [cross_cross_eq_smul_sub_smul',blade,dot_self_cross,zero_smul,sub_zero]

lemma unit_deriv {X : ℝ → V ℝ} {D : V ℝ} (i : HasDerivAt X D t)
    (j : X t ≠ 0) (k : X t ⨯₃ D = h • d) :
    HasDerivAt (fun s=>unit (X s)) ((h / (X t ⬝ᵥ X t)) • (d ⨯₃ unit (X t))) t := by
  have z:=dot_pos j
  have r:HasDerivAt (fun s=>len (X s)) ((X t ⬝ᵥ D) / len (X t)) t := by
    have u:=(Harbor.pairing i i).sqrt z.ne'
    rw [dotProduct_comm D (X t),←two_mul,mul_div_mul_left _ _ two_ne_zero] at u
    simpa only [len,root_real] using u
  have e := (r.fun_inv (len_pos j).ne').smul i
  have a : h • (d ⨯₃ X t) = (X t ⬝ᵥ X t) • D - (X t ⬝ᵥ D) • X t := by
    rw [←LinearMap.smul_apply,←map_smul,←k,cross_cross_eq_smul_sub_smul,dotProduct_comm D]
  have b := (len_pos j).ne'
  have v : (h / (X t ⬝ᵥ X t)) • (d ⨯₃ unit (X t)) =
      (len (X t))⁻¹ • D + (-(X t ⬝ᵥ D / len (X t)) / len (X t)^2) • X t := by
    rw [unit,map_smul,smul_smul,show h / (X t ⬝ᵥ X t) * (len (X t))⁻¹ =
      ((len (X t))⁻¹ / (X t ⬝ᵥ X t))*h by ring,←smul_smul,a,smul_sub,smul_smul,smul_smul,
      div_mul_cancel₀ _ z.ne',sub_eq_add_neg,←neg_smul]
    rw [show -((len (X t))⁻¹ / (X t ⬝ᵥ X t) * (X t ⬝ᵥ D)) =
      -(X t ⬝ᵥ D / len (X t)) / len (X t)^2 by rw [←len_sq];field_simp]
  rw [v]
  exact e

/-- The positive axis is set by the velocity triangle. This is a signed rate. -/
def rate (e : Fin 4 ≃ ι) (d : V ℝ) (x y : Four.Row ι ℝ) :=
  area e d x y / (blade e d x ⬝ᵥ blade e d x)

lemma rotating (p : HasDerivAt q y t) (j : area e d (q t) y ≠ 0) :
    HasDerivAt (fun s=>pole e d (q s)) (rate e d (q t) y • (d ⨯₃ pole e d (q t))) t :=
  unit_deriv (blade_deriv e d p) (blade_nonzero j) rotor_product

lemma tangent (p : d ⬝ᵥ d=1) (j : blade e d x ≠ 0) :
    (d ⨯₃ pole e d x) ⬝ᵥ (d ⨯₃ pole e d x)=1 := by
  have z : pole e d x ⬝ᵥ d=0 := by
    rw [pole,unit,smul_dotProduct,blade,dot_normal,smul_zero]
  rw [cross_dot_cross,p,z,pole,unit_one j,mul_zero,mul_one,sub_zero]

end Rotor
