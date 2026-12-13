module

public import ThreeBody.HillGap

/-! # The closure of the range excludes the collinear zero velocity curve -/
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

open Hill

theorem Contact.final_pressure (H : Contact M T q v) (he : M.binding (q 0) = h)
    (hd : 0 < d) (hb : ∀ s ∈ Ico 0 T, ‖distances (q s)‖ ≤ d)
    (hs : positive (distances (q T))) :
    h + (pullFloor M d * T)^2 * inertia M (distances (q T))/2 ≤
      potential M (distances (q T)) := by
  have hi : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := distances_cont.continuousAt.tendsto.comp (end_tendsto H.time H.continuous)
  have hc : Continuous (inertia M) := by unfold inertia;fun_prop
  have h₁ := (hc.continuousAt.tendsto.comp hl)
  have h₂ := (potential_cont M hs).tendsto.comp hl
  apply le_of_tendsto_of_tendsto
    (((((hi.const_mul (pullFloor M d)).pow 2).mul h₁).div_const 2).const_add h) h₂
  filter_upwards [Ioo_mem_nhdsLT H.time] with u hu
  have ht := Ioo_subset_Ico_self hu
  change h + (pullFloor M d*u)^2 * inertia M (distances (q u))/2 ≤ M.binding (q u)
  rw [inertia_eq]
  obtain ⟨t,ht',D⟩ := H.before ht
  have hw := D.energy ht'
  rw [Masses.energyOf,he] at hw
  linarith only [H.speed_floor hd hb ht,hw]

theorem FirstContact.gap (H : FirstContact M T q v) (hh : 0 < h) (he : M.binding (q 0) = h)
    (hs : positive (distances (q T))) :
    h + gain M h (distances (q T)) ≤ potential M (distances (q T)) := by
  have hd := Hill.cap_pos M h hs
  apply le_trans _ (H.final_pressure he hd
    (fun _ hu => H.all_lengths hh he le_rfl (Ico_subset_Icc_self hu)) hs)
  have hp := pullFloor_pos M hd
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_pos hp (minimumTime_pos M hh)).le
      (mul_le_mul_of_nonneg_left (H.time_floor H.line hh he) hp.le) 2)
      (inertia_pos M hs).le) (by norm_num))

namespace Hill
variable {s : Triple} [CompleteSpace E]

def possible (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (M : Masses) (h : ℝ) := Set.range (firstMap (E := E) (M := M) (h := h))

theorem closure_gap (hh : 0 < h) (hs : positive s)
    (hx : s ∈ closure (possible E M h)) :
    h + gain M h s ≤ potential M s := by
  have := mem_closure_iff_nhdsWithin_neBot.mp hx
  have ha := (gain_cont M h hs).continuousWithinAt (s := possible E M h)
  have hb := (potential_cont M hs).continuousWithinAt (s := possible E M h)
  apply le_of_tendsto_of_tendsto (ha.tendsto.const_add h) hb.tendsto
  filter_upwards [self_mem_nhdsWithin,(ordinary_near hs).filter_mono nhdsWithin_le_nhds] with y hy hp
  obtain ⟨X,rfl⟩ := hy
  obtain ⟨T,q,v,H,he,_,hw⟩ := firstMap_spec X
  rw [← hw] at hp ⊢
  exact H.gap hh he hp

theorem strictly_inside (hh : 0 < h) (hs : positive s)
    (hx : s ∈ closure (possible E M h)) : h < potential M s :=
  (lt_add_of_pos_right h (gain_pos M hh hs)).trans_le (closure_gap hh hs hx)

end Hill

end ThreeBody.Release
