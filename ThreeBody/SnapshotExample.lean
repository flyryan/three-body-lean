module

public import ThreeBody.TimeEnergy
public import ThreeBody.TimeExample
public import ThreeBody.MassMargin

/-! # An exact reconstruction problem with unequal masses and a right triangle -/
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

namespace Slice
open Metric Topology
variable {I J e : ℝ} {X Y : Domain E M h} {s z : Triple}

namespace RightTriangle
open Sundman Binary
def system : Masses := ⟨3,2,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def picture (A : Axes E) : Bodies E := (0,(3:ℝ) • A.u,(3:ℝ) • A.u+(4:ℝ) • A.w)

variable (A : Axes E)

theorem lengths : distances (picture A) = (3,4,5) := by
  have hw : ‖(3:ℝ) • A.u+(4:ℝ) • A.w‖ = 5 := by
    have he := norm_add_sq_real ((3:ℝ) • A.u) ((4:ℝ) • A.w)
    norm_num [real_inner_smul_left,real_inner_smul_right,A.perp,norm_smul,A.hu,A.hw] at he
    nlinarith [norm_nonneg ((3:ℝ) • A.u+(4:ℝ) • A.w)]
  norm_num [distances,leftGap,rightGap,picture,hw,norm_smul,A.hu,A.hw]

theorem rank : triangle (picture A) := by
  rw [← real_iff,lengths]
  norm_num [areaSq,heron]

theorem binding : system.binding (picture A) = 31/10 := by
  change Hill.potential system (distances (picture A)) = _
  rw [lengths]
  norm_num [Hill.potential,system]

theorem limit : timeBound system 2 < 9 := by
  have hc : kappa system < 15 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [Spread.kappa_square]
    norm_num [Spread.massSum,system,Masses.total]
  have hs : (7:ℝ)/5 < √2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  rw [timeBound,div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left hc pi_pos,pi_lt_d4,hs]

theorem cannot_start_far (H : Contact system 9 q v) (he : q 9 = picture A) :
    1/8 < system.binding (q 0) := by
  by_contra! h
  have hs := gaps_by_binding (H.rank _ (left_mem_Ico.mpr H.time)) (by norm_num) h
  have hw := H.early (d := 8) (by norm_num) (hs.mono (by norm_num [gapBound,system]))
    (by norm_num [system,Masses.total]) _ (right_mem_Icc.mpr H.time.le)
  rw [he,lengths] at hw
  norm_num [SeparatedBy] at hw

theorem fixed_energy [ProperSpace E] :
    ∃ T : ℝ, ∃ q v : ℝ → Bodies E, Drop system T q v ∧ system.binding (q 0) = 2 ∧
      q T = picture A ∧ T < 9 ∧ system.spread (v T)/2 = 11/10 ∧
      ∀ S : ℝ, ∀ p w : ℝ → Bodies E, Drop system S p w → system.binding (p 0) = 2 →
        p S = picture A → T = S ∧ EqOn q p (Icc 0 T) ∧ EqOn v w (Icc 0 T) := by
  obtain ⟨T,q,v,H,hb,he,hg⟩ := snapshot system (h := 2) (by norm_num) (rank A)
    (by rw [binding];norm_num)
  have ht := H.contact.time_lt
  rw [hb] at ht
  have hw := H.energy (right_mem_Icc.mpr H.time.le)
  rw [Masses.energyOf,he,binding,hb] at hw
  exact ⟨_,_,_,H,hb,he,ht.trans limit,by linarith only [hw],hg⟩

theorem fixed_time [ProperSpace E] :
    ∃ q v : ℝ → Bodies E, Drop system 9 q v ∧ q 9 = picture A ∧
      system.energyOf (q 9) (v 9) ∈ Ioo (-2) (-1/8) ∧
      system.spread (v 9)/2 ∈ Ioo (11/10) (119/40) ∧
      ∀ p w : ℝ → Bodies E, Drop system 9 p w → p 9 = picture A →
        EqOn q p (Icc 0 9) ∧ EqOn v w (Icc 0 9) := by
  obtain ⟨q,v,H,he,hg⟩ := dated_snapshot system (rank A) (T := 9) (by norm_num)
  obtain ⟨T,p,w,G,hb,hp,ht,_⟩ := fixed_energy A
  have h₁ := H.contact.longer G.contact (distances_eq.mp (congrArg distances (he.trans hp.symm))) ht
  rw [hb] at h₁
  have h₂ := cannot_start_far A H.contact he
  have hw := H.energy (right_mem_Icc.mpr H.time.le)
  refine ⟨_,_,H,he,hw.symm ▸ ⟨h₁,by linarith only [h₂]⟩,?_,hg⟩
  rw [Masses.energyOf,he,binding] at hw
  constructor <;> linarith only [h₁,h₂,hw]

end RightTriangle

end Slice

end ThreeBody.Release
