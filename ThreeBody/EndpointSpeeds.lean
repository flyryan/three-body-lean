module

public import ThreeBody.FlightExists

/-! # Continuity of the velocity trace at a nondegenerate endpoint -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


open Variational
variable {p q : E} {Z : ℕ → Path E} {M : ℝ}


namespace Variational

abbrev inwardFilter := (atTop : Filter ℕ) ×ˢ (𝓝[<] (1:ℝ))

omit [InnerProductSpace ℝ E] in
lemma approaching {x : ℕ → ℝ → E} (h : ∀ n, Modulus M (x n))
    (hx : Tendsto (fun n => x n 1) atTop (𝓝 p)) :
    Tendsto (fun z : ℕ × ℝ => x z.1 z.2) inwardFilter (𝓝 p) := by
  have hf : Tendsto (fun z : ℕ × ℝ => 1-z.2) inwardFilter (𝓝 0) := by
    have hh : Tendsto Prod.snd inwardFilter (𝓝 (1:ℝ)) :=
      tendsto_snd.mono_right nhdsWithin_le_nhds
    simpa only [sub_self] using hh.const_sub 1
  have hu := (hf.const_mul M).sqrt
  rw [mul_zero,Real.sqrt_zero] at hu
  have hl := hu.add (tendsto_iff_dist_tendsto_zero.mp (hx.comp
    (tendsto_fst (g := 𝓝[<] (1:ℝ)))))
  rw [add_zero] at hl
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => dist_nonneg)
  filter_upwards [tendsto_snd.eventually (Ioo_mem_nhdsLT zero_lt_one)] with z hz
  refine (dist_triangle _ (x z.1 1) _).trans (add_le_add ?_ le_rfl)
  rw [dist_comm,dist_eq_norm]
  exact Real.le_sqrt_of_sq_le (h z.1 _ (Ioo_subset_Icc_self hz) _ right hz.2.le)

omit [InnerProductSpace ℝ E] in
lemma approach_velocity [NormedSpace ℝ E] {v g : ℕ → ℝ → E} {w : ℝ → E} {l : E}
    (hg : Tendsto (fun z : ℕ × ℝ => g z.1 z.2) inwardFilter (𝓝 l))
    (hd : ∀ n, ∀ t ∈ inside, HasDerivAt (v n) (g n t) t)
    (he : ∀ n, Tendsto (v n) (𝓝[<] (1:ℝ)) (𝓝 (v n 1)))
    (hv : ∀ t ∈ inside, Tendsto (fun n => v n t) atTop (𝓝 (w t)))
    (hw : Tendsto w (𝓝[<] (1:ℝ)) (𝓝 (w 1))) :
    Tendsto (fun n => v n 1) atTop (𝓝 (w 1)) := by
  obtain ⟨p,hp,q,hq,hh⟩ := eventually_prod_iff.mp
    (hg.norm.eventually (gt_mem_nhds (lt_add_one ‖l‖)))
  obtain ⟨s,hs,hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hq
  let r := max s 0
  have hr : r < 1 := max_lt hs zero_lt_one
  have hr0 : 0 ≤ r := le_max_right _ _
  let C := ‖l‖+1
  have hu (n : ℕ) (hn : p n) (t : ℝ) (ht : t ∈ Ioo r 1) :
      dist (v n 1) (v n t) ≤ C*‖1-t‖ := by
    have hv' := ((he n).sub_const (v n t)).norm
    have hi : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    rw [dist_eq_norm]
    apply le_of_tendsto_of_tendsto hv' (((hi.sub_const t).norm).const_mul C)
    filter_upwards [Ioo_mem_nhdsLT hr] with b ha
    exact acceleration_control hr0 (hd n) (fun a h =>
      (hh hn (hb (show a ∈ Ioo s (1:ℝ) from ⟨(le_max_left _ _).trans_lt h.1,h.2⟩))).le) ht ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h3 : 0 < ε/3 := by positivity
  have hi : Tendsto id (𝓝[<] (1:ℝ)) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := ((hi.const_sub 1).norm).const_mul C
  rw [sub_self,norm_zero,mul_zero] at hl
  obtain ⟨t,ht,hs',hw'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hr)).and
    ((hl.eventually (gt_mem_nhds h3)).and (Metric.tendsto_nhds.mp hw _ h3))).exists
  have ha : t ∈ inside := ⟨hr0.trans_lt ht.1,ht.2⟩
  change C * ‖1-t‖ < ε/3 at hs'
  filter_upwards [hp,Metric.tendsto_nhds.mp (hv t ha) _ h3] with n hn he
  apply lt_of_le_of_lt (dist_triangle4 _ (v n t) (w t) _)
  linarith only [hu n hn t ht,hs',he,hw']

end Variational

namespace Flight

lemma trace_limit (H : ∀ n, Flight D 1 (Z n)) (B : ∀ n, BoundedArc M (Z n))
    (G : Flight D 1 P) (C : Convergence D 1 P Z) :
    Tendsto (fun n => ((Z n).v 1,(Z n).w 1)) atTop (𝓝 (P.v 1,P.w 1)) := by
  have hg := acceleration_limit G.end_reg (tendsto_const_nhds (x := 0))
    (tendsto_const_nhds (x := 1))
    (approaching (fun n => (B n).mx) (C.x _ right))
    (approaching (fun n => (B n).my) (C.y _ right))
  exact (approach_velocity (g := fun n t =>
    -(D.matrix 0 1 ((Z n).x t) ((Z n).y t)).X ((Z n).x t) ((Z n).y t))
    hg.1 (fun n t ht => ((H n).flow t ht).dv) (fun n => (H n).vl) C.v G.vl).prodMk_nhds
    (approach_velocity (g := fun n t =>
    -(D.matrix 0 1 ((Z n).x t) ((Z n).y t)).Y ((Z n).x t) ((Z n).y t))
    hg.2 (fun n t ht => ((H n).flow t ht).dw) (fun n => (H n).wl) C.w G.wl)

end Flight

end ThreeBody
