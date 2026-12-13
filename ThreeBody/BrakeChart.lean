module

public import ThreeBody.BrakeCoordinates

/-! # The plane of triangles at one fixed binding energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Axes
variable (A : Axes E) (M : Masses) {h a : ℝ}

lemma model_binding (ha : 0 < a) (z : ℂ) :
    M.binding (A.model a z) = M.binding (A.model 1 z) / a := by
  simp only [Masses.binding,model,sub_zero,add_sub_cancel_left,one_smul]
  simp only [← smul_add,norm_smul,Real.norm_of_nonneg ha.le,div_eq_mul_inv,mul_inv]
  ring

def size (h : ℝ) (z : ℂ) := M.binding (A.model 1 z) / h

lemma size_pos (hh : 0 < h) (z : ℂ) : 0 < A.size M h z :=
  div_pos (Sundman.binding_pos M (Sundman.ordinary_triangle M (A.model_triangle one_pos z))) hh

lemma at_energy (hh : 0 < h) (z : ℂ) :
    M.binding (A.model (A.size M h z) z) = h := by
  rw [A.model_binding M (A.size_pos M hh z),size]
  have hp := Sundman.binding_pos M (Sundman.ordinary_triangle M (A.model_triangle one_pos z))
  field_simp

def chart (hh : 0 < h) (z : ℂ) : Domain E M h :=
  ⟨distances (A.model (A.size M h z) z),_,A.model_triangle (A.size_pos M hh z) z,
    A.at_energy M hh z,rfl⟩

theorem chart_onto (hh : 0 < h) : Function.Surjective (A.chart M hh) := by
  intro X
  obtain ⟨Q,hq,hb,he⟩ := X.property
  obtain ⟨a,z,ha,hd⟩ := A.model_surj hq
  have h₁ := (hd.binding M).trans hb
  rw [A.model_binding M ha] at h₁
  have h₂ : A.size M h z = a := by
    rw [size,div_eq_iff hh.ne',(div_eq_iff ha.ne').mp h₁,mul_comm]
  refine ⟨z,Subtype.ext ?_⟩
  change distances (A.model (A.size M h z) z) = X.val
  rw [h₂,distances_eq.mpr hd,he]

theorem chart_injective (hh : 0 < h) : Function.Injective (A.chart M hh) := by
  intro z w he
  have h₁ := congrArg (fun X : Domain E M h => X.val) he
  change distances (A.model (A.size M h z) z) = distances (A.model (A.size M h w) w) at h₁
  have h₂ := congrArg Prod.fst h₁
  rw [A.model_base (A.size_pos M hh z),A.model_base (A.size_pos M hh w)] at h₂
  rw [← h₂] at h₁
  have hp := A.size_pos M hh z
  have hr := congrArg along h₁
  have hi := congrArg across h₁
  rw [A.model_along hp,A.model_along hp] at hr
  rw [A.model_across hp,A.model_across hp] at hi
  exact Complex.ext (mul_left_cancel₀ hp.ne' hr) (exp_injective (mul_left_cancel₀ hp.ne' hi))

theorem chart_continuous (hh : 0 < h) : Continuous (A.chart M hh) := by
  have ha : Continuous (A.model 1) := by unfold model arm;fun_prop
  have hb : Continuous (A.size M h) := by
    apply continuous_iff_continuousAt.mpr
    exact fun z => ((binding_at M (A.model_triangle one_pos z)).comp ha.continuousAt).div_const h
  have hc : Continuous (fun z => A.model (A.size M h z) z) := by unfold model arm;fun_prop
  exact (distances_cont.comp hc).subtype_mk _

end Axes

end ThreeBody.Release
