module

public import ThreeBody.BrakeDisk
public import ThreeBody.BrakeTriple

/-! # Every sufficiently small collinear target occurs, including an exact collision of any chosen pair -/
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

def equiParam : ℂ := ⟨-1/2,log (√(3/4))⟩

variable (A : Axes E)

lemma model_equi (a : ℝ) (ha : 0 < a) :
    distances (A.model a equiParam) = (a,a,a) := by
  have he : ‖A.arm equiParam‖^2 = 1 := by
    rw [A.arm_size]
    simp only [equiParam,exp_log (by positivity : 0 < √(3/4 : ℝ)),sq_sqrt (by norm_num : 0 ≤ (3/4:ℝ))]
    norm_num
  have hw : ‖A.u+A.arm equiParam‖^2 = 1 := by
    rw [norm_add_sq_real,A.hu,he,A.arm_dot]
    norm_num [equiParam]
  have norm_one {x : E} (h : ‖x‖^2 = 1) : ‖x‖ = 1 := by
    nlinarith only [h,norm_nonneg x]
  rw [distances,(A.model_gaps a equiParam).1,(A.model_gaps a equiParam).2]
  change (_,_,‖a • A.u + a • A.arm equiParam - (0:E)‖) = _
  rw [sub_zero,← smul_add]
  simp only [norm_smul,Real.norm_of_nonneg ha.le,A.hu,norm_one he,norm_one hw,mul_one]

end Axes

variable [ProperSpace E] {h : ℝ}

theorem origin_hit (A : Axes E) (M : Masses) (hh : 0 < h) :
    firstMap (A.chart M hh Axes.equiParam) = 0 := by
  apply (firstMap_origin _).mpr
  have hw : (A.chart M hh Axes.equiParam).val = (_ : Triple) :=
    A.model_equi _ (A.size_pos M hh Axes.equiParam)
  rw [hw]
  exact ⟨rfl,rfl⟩

theorem nearby_origin (A : Axes E) (M : Masses) (hh : 0 < h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ lineSet, ‖y‖ < δ →
      ∃! X : Domain E M h, firstMap X = y := by
  obtain ⟨δ,hd,hs⟩ := nearby_unique (A.chart M hh Axes.equiParam) one_pos
  rw [origin_hit A M hh] at hs
  refine ⟨δ,hd,fun y hy h => ?_⟩
  obtain ⟨X,⟨he,_⟩,_⟩ := hs y hy (by rwa [dist_zero_right])
  exact ⟨X,he,fun Y hY => firstMap_injective M _ (hY.trans he.symm)⟩

theorem small_binary (A : Axes E) (M : Masses) (hh : 0 < h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0:ℝ) δ,
      (∃! X : Domain E M h, firstMap X = (0,r,r)) ∧
      (∃! X : Domain E M h, firstMap X = (r,0,r)) ∧
      (∃! X : Domain E M h, firstMap X = (r,r,0)) := by
  obtain ⟨δ,hd,hs⟩ := nearby_origin A M hh
  refine ⟨δ,hd,?_⟩
  intro r hr
  have hr' := hr.1.le
  have he := hr.2
  refine ⟨hs _ ?_ ?_,hs _ ?_ ?_,hs _ ?_ ?_⟩ <;>
    simp [lineSet,OnLine,Prod.norm_def,Real.norm_of_nonneg hr',hr',he]

end ThreeBody.Release
