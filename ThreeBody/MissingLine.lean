module

public import ThreeBody.UniformExclusion

/-! # An energetically allowed ordinary lineup that cannot even be approached from rest -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Missing
open Hill

def mass : Masses := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def radius : ℝ := 9999/10000
def speed : ℝ := √(5/79992)
def record : Triple := (radius,radius,2*radius)

lemma radius_pos : 0 < radius := by unfold radius;norm_num
lemma speed_pos : 0 < speed := by unfold speed;positivity
lemma speed_sq : speed^2 = 5/79992 := sq_sqrt (by norm_num)

theorem allowed_missing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    record ∈ lineSet ∧ Hill.positive record ∧ 5/2 < potential mass record ∧
      record ∉ closure (possible E mass (5/2)) := by
  have hr : record = radius • ((1,1,2) : Triple) := by
    simp [record,Prod.smul_mk,mul_comm]
  rw [hr]
  exact Spread.equal_exclusion E ⟨rfl,rfl⟩ (by norm_num) (by norm_num [Hill.positive])
    (Or.inl (by norm_num)) (by norm_num [Hill.potential,mass])
    (by norm_num [radius]) (by norm_num [radius])

variable (A : Axes E)

def position : Bodies E := ((-radius) • A.u,0,radius • A.u)
def velocity : Bodies E :=
  (speed • (A.u+A.w),(-2*speed) • A.w,speed • (A.w-A.u))

theorem lengths : distances (position A) = record := by
  have he : radius • A.u - (-radius) • A.u = (2*radius) • A.u := by module
  simp only [distances,leftGap,rightGap,position,zero_sub,sub_zero,he,norm_neg,norm_smul,
    Real.norm_eq_abs,abs_of_pos radius_pos,abs_of_pos (mul_pos (by norm_num : (0:ℝ)<2) radius_pos),
    A.hu,mul_one,record]

theorem no_spin : NoSpin mass (position A) (velocity A) := by
  intro u z
  simp only [Masses.angular,Masses.relative,mass,components,position,velocity,
    inner_add_left,inner_sub_left,real_inner_smul_left,inner_zero_left,Real.inner_apply]
  ring

theorem kinetic : mass.spread (velocity A) / 2 = 5/19998 := by
  have h := mass.centered_formula (velocity A)
  have hc : mass.center (velocity A) = 0 := by
    simp only [Masses.center,mass,velocity,one_smul]
    module
  rw [hc,norm_zero] at h
  simp only [mass,velocity,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_add_sq_real,
    norm_sub_sq_real,real_inner_comm A.w A.u,A.hu,A.hw,speed_sq] at h
  simp only [mass,velocity]
  linarith only [h]

theorem energy : mass.energyOf (position A) (velocity A) = -(5/2) := by
  have hw : mass.binding (position A) = Hill.potential mass (distances (position A)) := rfl
  rw [Masses.energyOf,kinetic,hw,lengths]
  norm_num [Hill.potential,record,mass,radius]

theorem inward : mass.relative (position A) (velocity A) < 0 := by
  have hp := mul_pos radius_pos speed_pos
  simp only [Masses.relative,mass,Masses.total,position,velocity,inner_sub_left,inner_sub_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,inner_zero_left,real_inner_self_eq_norm_sq,A.hu,A.perp]
  linarith only [hp]

theorem transverse :
    0 < ⟪(velocity A).1-(2:ℝ) • (velocity A).2.1+(velocity A).2.2,A.w⟫ := by
  simp only [velocity,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,A.hw,A.perp]
  linarith only [speed_pos]

theorem example_missing [CompleteSpace E] :
    mass.energyOf (position A) (velocity A) = -(5/2) ∧
    NoSpin mass (position A) (velocity A) ∧ mass.relative (position A) (velocity A) < 0 ∧
    0 < ⟪(velocity A).1-(2:ℝ) • (velocity A).2.1+(velocity A).2.2,A.w⟫ ∧
    distances (position A) ∉ closure (possible E mass (5/2)) := by
  refine ⟨energy A,no_spin A,inward A,transverse A,?_⟩
  rw [lengths]
  exact (allowed_missing E).2.2.2

end Missing

end ThreeBody.Release
