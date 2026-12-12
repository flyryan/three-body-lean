module

public import ThreeBody.Ejection

/-! # Monotonicity across isolated singular times -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Sundman
variable {T a b t s : ℝ} {good : ℝ → Prop}

/-- Immediately to the right of each time before T there is a nonempty
open interval of ordinary times. No fixed spacing or count is assumed. -/
def Pieces (T : ℝ) (good : ℝ → Prop) :=
  ∀ t ∈ Ico 0 T, ∃ s > t, ∀ u ∈ Ioo t s, good u

variable {f : ℝ → ℝ}

/-- A continuous function cannot decrease if immediately after each
point it has nonnegative derivative up to the next ordinary subinterval. -/
theorem Pieces.compare (H : Pieces T good) (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ioo a b, good t → ∃ d ≥ 0, HasDerivAt f d t) : f a ≤ f b := by
  by_contra! hn
  have hlt : a < b := hab.lt_of_ne (fun e => hn.ne (congrArg f e.symm))
  let ε := (f a - f b)/(2*(b-a))
  have he : 0 < ε := div_pos (sub_pos.mpr hn) (by linarith only [hlt])
  have he' : ε*(2*(b-a)) = f a-f b := div_mul_cancel₀ _ (by linarith only [hlt])
  let G := fun t => f t+ε*t
  have hg : ContinuousOn G (Icc a b) := hc.add (continuousOn_const.mul continuousOn_id)
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hg
  have hu' : u < b := by
    refine hu.2.lt_of_ne ?_
    rintro rfl
    have hh : G a ≤ G u := hm (left_mem_Icc.mpr hab)
    unfold G at hh
    linarith only [hh,he',hn]
  obtain ⟨v,hv,hg'⟩ := H u ⟨ha.trans hu.1,hu'.trans_le hb⟩
  have hm' := lt_min hu' hv
  have hsub : Icc u (min b v) ⊆ Icc a b :=
    Icc_subset_Icc hu.1 (min_le_left _ _)
  have hh : StrictMonoOn G (Icc u (min b v)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hg.mono hsub)
    rw [interior_Icc]
    intro t ht
    obtain ⟨htb,htv⟩ := lt_min_iff.mp ht.2
    obtain ⟨d,hp,hder⟩ := hd t ⟨hu.1.trans_lt ht.1,htb⟩ (hg' t ⟨ht.1,htv⟩)
    have hv' : HasDerivAt G (d+ε*1) t := hder.add ((hasDerivAt_id' t).const_mul ε)
    rw [hv'.deriv,mul_one]
    exact add_pos_of_nonneg_of_pos hp he
  have hlast := right_mem_Icc.mpr hm'.le
  exact (hh (left_mem_Icc.mpr hm'.le) hlast hm').not_ge (hm (hsub hlast))

theorem Pieces.slope (H : Pieces T good) (ha : 0 ≤ a) (hb : b ≤ T) (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) {k : ℝ}
    (hd : ∀ t ∈ Ioo a b, good t → ∃ d ≥ k, HasDerivAt f d t) :
    k*(b-a) ≤ f b-f a := by
  have he : f a-k*a ≤ f b-k*b := by
    apply H.compare ha hb hab (hc.sub (continuousOn_const.mul continuousOn_id))
    intro t ht hg
    obtain ⟨d,hk,hd'⟩ := hd t ht hg
    exact ⟨d-k*1,by linarith only [hk],hd'.sub ((hasDerivAt_id' t).const_mul k)⟩
  linarith only [he]

theorem Pieces.conserved (H : Pieces T good) (hc : ContinuousOn f (Ico 0 T))
    (hd : ∀ t ∈ Ioo 0 T, good t → HasDerivAt f 0 t) (ht : t ∈ Ico 0 T) : f t = f 0 := by
  have hs : Icc 0 t ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩
  have hh (u : ℝ) (hu : u ∈ Ioo 0 t) (hg : good u) := hd u ⟨hu.1,hu.2.trans ht.2⟩ hg
  have h₁ := H.compare le_rfl ht.2.le ht.1 (hc.mono hs)
    (fun u hu hg => ⟨0,le_rfl,hh u hu hg⟩)
  have h₂ := H.compare le_rfl ht.2.le ht.1 (hc.neg.mono hs)
    (fun u hu hg => ⟨-0,by simp,(hh u hu hg).neg⟩)
  exact le_antisymm (neg_le_neg_iff.mp h₂) h₁

end Sundman

end ThreeBody
