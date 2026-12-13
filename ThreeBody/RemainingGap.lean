module

public import ThreeBody.RemainingSpeed
public import ThreeBody.ReleaseTimer

/-! # A quantitative exclusion of close encounters well before first contact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {a d h : ℝ}

def SeparatedBy (a : ℝ) (s : Triple) : Prop := a ≤ s.1 ∧ a ≤ s.2.1 ∧ a ≤ s.2.2

lemma SeparatedBy.mono {s : Triple} (H : SeparatedBy d s) (hd : a ≤ d) : SeparatedBy a s :=
  ⟨hd.trans H.1,hd.trans H.2.1,hd.trans H.2.2⟩

def gapBound (M : Masses) (h : ℝ) :=
  min (M.G*M.m₁*M.m₂) (min (M.G*M.m₂*M.m₃) (M.G*M.m₁*M.m₃)) / h

lemma gapBound_pos (M : Masses) (hh : 0 < h) : 0 < gapBound M h := by
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold gapBound
  positivity

lemma gaps_by_binding (hq : triangle Q) (hh : 0 < h) (hb : M.binding Q ≤ h) :
    SeparatedBy (gapBound M h) (distances Q) := by
  obtain ⟨hx,hy,hz⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have hu : 0 < M.G*M.m₁*M.m₂/‖Q.2.1-Q.1‖ := by positivity
  have hv : 0 < M.G*M.m₂*M.m₃/‖Q.2.2-Q.2.1‖ := by positivity
  have hw : 0 < M.G*M.m₁*M.m₃/‖Q.2.2-Q.1‖ := by positivity
  simp only [SeparatedBy,gapBound,distances,leftGap,rightGap,div_le_iff₀ hh]
  unfold Masses.binding at hb
  refine ⟨(min_le_left _ _).trans ?_,((min_le_right _ _).trans
    (min_le_left _ _)).trans ?_,((min_le_right _ _).trans (min_le_right _ _)).trans ?_⟩
  · rw [mul_comm _ h,← div_le_iff₀ hx];linarith only [hb,hv,hw]
  · rw [mul_comm _ h,← div_le_iff₀ hy];linarith only [hb,hu,hw]
  rw [mul_comm _ h,← div_le_iff₀ hz];linarith only [hb,hu,hv]

lemma diameter_size (M : Masses) (h : ‖distances Q‖ ≤ d) :
    M.spread Q ≤ Sundman.weight M * d^2 := by
  simp only [distances,leftGap,rightGap,Prod.norm_def,max_le_iff,norm_norm] at h
  have := M.h₁
  have := M.h₂
  have := M.h₃
  have := M.total_pos
  simp only [Masses.spread,Masses.relative,real_inner_self_eq_norm_sq,Sundman.weight,add_mul]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.1 2) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.2.1 2) (by positivity)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h.2.2 2) (by positivity))

def earlyGap (M : Masses) (h d r : ℝ) :=
  gapBound M (h+Sundman.weight M*d^2/(2*r^2))

theorem earlyGap_pos (M : Masses) (hh : 0 < h) (d r : ℝ) : 0 < earlyGap M h d r := by
  have := Sundman.weight_pos M
  apply gapBound_pos
  positivity

theorem Contact.separated (H : Contact M T q v) (hh : 0 < h) (he : M.binding (q 0) = h)
    (hd : ‖distances (q 0)‖ ≤ d) (hr : 0 < r) (ht : 0 ≤ t) (ht' : t ≤ T-r) :
    SeparatedBy (earlyGap M h d r) (distances (q t)) := by
  have hc : t ∈ Ico 0 T := ⟨ht,ht'.trans_lt (sub_lt_self _ hr)⟩
  have ho := H.rank _ hc
  have := Sundman.weight_pos M
  apply gaps_by_binding ho (by positivity)
  obtain ⟨u,hu,D⟩ := H.before hc
  have hw := D.energy hu
  rw [Masses.energyOf,he] at hw
  have hv : 0 ≤ M.spread (v t) := by
    obtain ⟨F,hf⟩ := M.exists_euler
    rw [M.spread_eq hf]
    positivity
  have hs := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le
    (show r ≤ T-t by linarith only [ht']) 2) hv
  have hi := H.shrinks.antitoneOn (left_mem_Icc.mpr H.time.le) (Ico_subset_Icc_self hc) ht
  have h₁ := hs.trans ((H.remaining_speed hc).trans (hi.trans (diameter_size M hd)))
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [h₁,congrArg (· * r^2) hw]

end ThreeBody.Release
