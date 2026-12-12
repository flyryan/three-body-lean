module

public import ThreeBody.FixedBounds

/-! # Terminal velocities at a regular triangle in the zero-softening limit -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] {D : Euler ι}
variable {T S : ℝ} {P Q : Path E} {t : ℝ}


namespace Variational

omit [InnerProductSpace ℝ E] in
lemma acceleration_control [NormedSpace ℝ E] {g v : ℝ → E} {s A : ℝ}
    (hs : 0 ≤ s) (hd : ∀ t ∈ inside, HasDerivAt v (g t) t)
    (hb : ∀ t ∈ Ioo s 1, ‖g t‖ ≤ A) {a b : ℝ} (ha : a ∈ Ioo s 1) (ht : b ∈ Ioo s 1) :
    ‖v b-v a‖ ≤ A*‖b-a‖ :=
  (convex_Ioo s (1:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t (h : t ∈ Ioo s (1:ℝ)) => (hd t ⟨hs.trans_lt h.1,h.2⟩).hasDerivWithinAt) hb ha ht

omit [InnerProductSpace ℝ E] in
lemma end_velocity [NormedSpace ℝ E] [CompleteSpace E] {g v : ℝ → E} {z : E}
    (hd : ∀ t ∈ inside, HasDerivAt v (g t) t)
    (hl : Tendsto g (𝓝[<] (1:ℝ)) (𝓝 z)) :
    ∃ w, Tendsto v (𝓝[<] (1:ℝ)) (𝓝 w) := by
  let C := ‖z‖+1
  have hc : 0 < C := by unfold C; positivity
  have hh : ∀ᶠ t in 𝓝[<] (1:ℝ), t ∈ inside ∧ ‖g t‖ < C :=
    (eventually_mem_set.mpr (Ioo_mem_nhdsLT zero_lt_one)).and (hl.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖)))
  obtain ⟨s,hs,hb⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hh
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hs (zero_lt_one : (0:ℝ) < 1))
  refine register_end hr' (sq_pos_of_pos hc) v ?_
  intro a b ha ht hab
  have hga : a ∈ Ioo (max s 0) (1:ℝ) := ⟨hr.trans_le ha,hab.trans ht⟩
  have hgb : b ∈ Ioo (max s 0) (1:ℝ) := ⟨hga.1.trans hab,ht⟩
  have hu := acceleration_control (le_max_right s (0:ℝ)) hd
    (fun t h => (hb (show t ∈ Ioo s (1:ℝ) from
      ⟨(le_max_left _ _).trans_lt h.1,h.2⟩)).2.le) hga hgb
  rw [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hab)] at hu
  have hd1 : b-a ≤ 1 := by linarith only [ht,(le_max_right s (0:ℝ)).trans_lt hga.1]
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ?_
  rw [mul_pow,mul_comm (b-a) (C^2)]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [hd1,hab] : (b-a)^2 ≤ b-a) (sq_nonneg C)

def finishVelocity (P : Path E) (a b : E) : Path E :=
  ⟨P.x,P.y,fun t => if t < 1 then P.v t else a,fun t => if t < 1 then P.w t else b⟩

lemma finishDynamics {a b : E} (h : Dynamics D 0 1 P t) (ht : t ∈ inside) :
    Dynamics D 0 1 (finishVelocity P a b) t := by
  have hv : (finishVelocity P a b).v =ᶠ[𝓝 t] P.v := by
    filter_upwards [gt_mem_nhds ht.2] with u hu
    exact ite_eq_left hu
  have hw : (finishVelocity P a b).w =ᶠ[𝓝 t] P.w := by
    filter_upwards [gt_mem_nhds ht.2] with u hu
    exact ite_eq_left hu
  refine ⟨h.safe,?_,?_,h.dv.congr_of_eventuallyEq hv,h.dw.congr_of_eventuallyEq hw⟩
  · rw [hv.eq_of_nhds]
    exact h.dx
  rw [hw.eq_of_nhds]
  exact h.dy

theorem regular_finish [CompleteSpace E] (hx0 : P.x 0 = 0) (hy0 : P.y 0 = 0)
    (hx : ContinuousOn P.x unit) (hy : ContinuousOn P.y unit)
    (hr : 0 < P.detGram 1) (hf : ∀ t ∈ inside, Dynamics D 0 1 P t)
    (hs : Spread P.x P.y) :
    ∃ a b : E, Flight D 1 (finishVelocity P a b) := by
  have h := acceleration_limit (regular_rank (D := D) hr)
    (tendsto_const_nhds (x := 0)) (tendsto_const_nhds (x := 1))
    (end_tendsto zero_lt_one hx) (end_tendsto zero_lt_one hy)
  obtain ⟨a,ha⟩ := end_velocity (fun t ht => (hf t ht).dv) h.1
  obtain ⟨b,hb⟩ := end_velocity (fun t ht => (hf t ht).dw) h.2
  have hu := hs.end_rank hx hy hr
  refine ⟨a,b,one_pos,hx0,hy0,hx,hy,?_,?_,fun _ ht => finishDynamics (hf _ ht) ht,?_⟩
  · simp only [finishVelocity,lt_self_iff_false,ite_false]
    apply ha.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact (ite_eq_left ht.2).symm
  · simp only [finishVelocity,lt_self_iff_false,ite_false]
    apply hb.congr'
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    exact (ite_eq_left ht.2).symm
  intro t ht
  rcases ht.2.eq_or_lt with he|he
  · subst t; exact hr
  exact hu t ⟨ht.1,he⟩

end Variational

end ThreeBody
