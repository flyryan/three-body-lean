module

public import ThreeBody.OrbitForce

/-! # The velocity of the distant body stays regular at a binary collision -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

namespace Far
open Axis
variable {a b c d e h k u l n j z : ℝ} {ι : Type*} {L : Filter ι}

namespace ReleaseData
variable (D : ReleaseData E M)

def rOut (t : ℝ) := D.ε * radius M (D.q t)
def vOut (t : ℝ) := outward M D.ε (D.q t) (D.v t)
def W (t : ℝ) := outerField M (D.ε*left (D.q t)) (D.ε*right (D.q t)) (D.rOut t)
    (D.ε*D.track.a t) (D.track.C t) + centrifugal M D.ε (D.rOut t) (D.track.H t)

lemma rOut_cont : ContinuousOn D.rOut (Icc 0 D.T) :=
  continuousOn_const.mul (D.y_cont.norm.div_const _)

lemma vOut_cont : ContinuousOn D.vOut (Ico 0 D.T) := by
  have hv := D.first.toContact.segment.velocities
  have hx := hv.snd.snd.sub hv.snd.fst
  have hy : ContinuousOn (fun t => y M (D.v t)) (Ico 0 D.T) :=
    ((hv.fst.sub hv.snd.fst).const_smul _).sub (hx.const_smul _)
  have hq := D.y_cont.mono Ico_subset_Icc_self
  exact continuousOn_const.mul ((hy.inner (𝕜 := ℝ) hq).div hq.norm
    (fun _ ht => (outer_pos M (D.first.rank _ ht)).ne'))

lemma vOut_zero : D.vOut 0 = 0 := by
  rw [vOut,D.first.rest]
  simp [outward,y,x,rightGap]

lemma drOut (ht : t ∈ Ico 0 D.T) : HasDerivAt D.rOut (D.vOut t) t :=
  orbit_deriv D.first D.ε ht

lemma dvOut (ht : t ∈ Ioo 0 D.T) : HasDerivAt D.vOut (D.ε^3 * D.W t) t := by
  rw [W,D.H_eq (Ioo_subset_Ico_self ht)]
  exact outer_scaled_deriv D.first D.small ht

lemma outer_extension (hk : 0 < k) (he : D.ε ≤ 1)
    (hb : ∀ t ∈ Ioo 0 D.T, |D.W t| ≤ k) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Icc 0 D.T) ∧ EqOn v D.vOut (Ico 0 D.T) ∧
      ∀ t ∈ Ioo 0 D.T, |v t| ≤ k * D.T := by
  have step (a b : ℝ) (ha : a ∈ Ico 0 D.T) (hb' : b ∈ Ico 0 D.T) (hab : a < b) :
      |D.vOut b - D.vOut a| ≤ k * |b-a| := by
    have hi {u} (h : u ∈ Ioo a b) : u ∈ Ioo 0 D.T := ⟨ha.1.trans_lt h.1,h.2.trans hb'.2⟩
    obtain ⟨u,hu,hh⟩ := exists_hasDerivAt_eq_slope D.vOut (fun t => D.ε^3 * D.W t)
      hab (D.vOut_cont.mono fun _ h => ⟨ha.1.trans h.1,h.2.trans_lt hb'.2⟩)
      (fun _ ht => D.dvOut (hi ht))
    rw [eq_div_iff (sub_pos.mpr hab).ne'] at hh
    rw [← hh,abs_mul,abs_mul,abs_of_pos (pow_pos D.small _)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ D.small.le he)).trans (hb u (hi hu)))
      (abs_nonneg _)
  have hl : LipschitzOnWith (⟨k,hk.le⟩ : NNReal) D.vOut (Ico 0 D.T) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro b hb' a ha
    rw [Real.dist_eq,Real.dist_eq]
    rcases lt_trichotomy a b with h|rfl|h
    · exact step a b ha hb' h
    · simp
    rw [abs_sub_comm,abs_sub_comm b a]
    exact step b a hb' ha h
  obtain ⟨v,hv,hf⟩ := hl.extend_real
  refine ⟨v,hv.continuous.continuousOn,hf.symm,?_⟩
  intro t ht
  rw [hf.symm (Ioo_subset_Ico_self ht)]
  have hh := step 0 t (left_mem_Ico.mpr D.first.time) (Ioo_subset_Ico_self ht) ht.1
  rw [D.vOut_zero,sub_zero,sub_zero,abs_of_pos ht.1] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht.2.le hk.le)

end ReleaseData

end Far

end ThreeBody.Release
