module

public import ThreeBody.ReleaseSlice
public import ThreeBody.HillScale

/-! # Two ways to rescale a triangle while preserving its shape -/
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

open Hill Binary

def genuine (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (s : Triple) :=
  ∃ Q : Bodies E, triangle Q ∧ distances Q = s

lemma real_iff (Q : Bodies E) :
    0 < areaSq (distances Q) ↔ triangle Q := by
  rw [area_eq_lengths]
  exact mul_pos_iff_of_pos_left (by norm_num)

lemma genuine.area (hs : genuine E s) : 0 < areaSq s := by
  obtain ⟨Q,hq,rfl⟩ := hs
  exact (real_iff Q).mpr hq

lemma genuine.ordinary (M : Masses) (hs : genuine E s) : Hill.positive s := by
  obtain ⟨Q,hq,rfl⟩ := hs
  exact Sundman.lengths (Sundman.ordinary_triangle M hq)

lemma lengths_scale (Q : Bodies E) (ha : 0 < a) :
    distances (a • Q) = a • distances Q := by
  simp only [distances,leftGap,rightGap,Prod.smul_fst,Prod.smul_snd,← smul_sub,
    norm_smul,Real.norm_of_nonneg ha.le,smul_eq_mul,Prod.smul_mk]

lemma area_scale (a : ℝ) (s : Triple) : areaSq (a • s) = a^4 * areaSq s := by
  simp only [areaSq,heron,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

lemma genuine.scale (hs : genuine E s) (ha : 0 < a) : genuine E (a • s) := by
  obtain ⟨Q,hq,rfl⟩ := hs
  refine ⟨a • Q,(real_iff _).mp ?_,lengths_scale Q ha⟩
  rw [lengths_scale Q ha,area_scale]
  exact mul_pos (pow_pos ha _) ((real_iff Q).mpr hq)

lemma real_data (X : Domain E M h) : genuine E X.val ∧ Hill.potential M X.val = h := by
  obtain ⟨Q,hq,hb,hd⟩ := X.property
  exact ⟨⟨Q,hq,hd⟩,by rw [← hd];exact hb⟩

def normalize (M : Masses) (h : ℝ) (s : Triple) := (Hill.potential M s/h) • s

lemma normalized (hh : 0 < h) (hs : genuine E s) :
    ∃ Q : Bodies E, triangle Q ∧ M.binding Q = h ∧ distances Q = normalize M h s := by
  have hp := potential_pos M (hs.ordinary M)
  obtain ⟨Q,hq,he⟩ := hs.scale (div_pos hp hh)
  refine ⟨Q,hq,?_,he⟩
  change Hill.potential M (distances Q) = h
  rw [he,scaled_potential,div_div_cancel₀ hp.ne']

lemma normalize_fixed (X : Domain E M h) (hh : 0 < h) : normalize M h X.val = X.val := by
  rw [normalize,(real_data X).2,div_self hh.ne',one_smul]

def toLevel (M : Masses) (I : ℝ) (s : Triple) := √(I/inertia M s) • s

lemma toLevel_scale (M : Masses) (I : ℝ) (s : Triple) (ha : 0 < a) :
    toLevel M I (a • s) = toLevel M I s := by
  rw [toLevel,toLevel,scaled_inertia,mul_comm (a^2),← div_div,Real.sqrt_div' _ (sq_nonneg a),
    Real.sqrt_sq ha.le,smul_smul,div_mul_cancel₀ _ ha.ne']

lemma restore (M : Masses) (hh : 0 < h) (hs : Hill.positive s) :
    toLevel M (inertia M s) (normalize M h s) = s := by
  rw [normalize,toLevel_scale M _ _ (div_pos (potential_pos M hs) hh),
    toLevel,div_self (inertia_pos M hs).ne',Real.sqrt_one,one_smul]

end Slice

end ThreeBody.Release
