module

public import ThreeBody.TimeWindow

/-! # The energy of the direct launch as a function of triangle and time -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Placement (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {Q : Bodies E // triangle Q}

lemma Collapse.due {M : Masses} {Q V : Bodies E} {b : E} {t : ℝ} (h : Collapse M Q b t V) :
    0 < t := by
  obtain ⟨_,_,_,H,_⟩ := h
  exact H.time

namespace Placement

variable (M : Masses)

lemma size_pos (x : Placement E) : 0 < M.spread x.val := by
  obtain ⟨F,h⟩ := M.exists_euler
  rw [M.spread_eq h]
  exact ((F.triangle_iff _).mpr x.property).size

lemma size_cont : Continuous (fun x : Placement E => M.spread x.val) := by
  unfold Masses.spread Masses.relative
  fun_prop

lemma binding_cont : Continuous (fun x : Placement E => M.binding x.val) := by
  obtain ⟨F,h⟩ := M.exists_euler
  simp only [M.binding_eq h]
  apply continuous_iff_continuousAt.mpr
  intro x
  have hq := (F.project_cont.comp continuous_subtype_val).tendsto x
  have hr := ((F.triangle_iff _).mpr x.property).regular F.frame
  have hl := Variational.soft_limit hr (tendsto_const_nhds (x := 0)) hq.fst_nhds hq.snd_nhds
  simp only [Euler.soft_zero] at hl
  exact hl

variable [ProperSpace E]

/-- Only positive arguments of the duration variable have physical meaning. -/
def energy (x : Placement E) (t : ℝ) : ℝ :=
  if ht : 0 < t then M.energyOf x.val ((physical_graph (E := E) M).choose
    (⟨(x.val,t),x.property,ht⟩,0)) else 0

theorem at_time {x : Placement E} {t : ℝ} {V : Bodies E} {b : E}
    (h : Collapse M x.val b t V) : energy M x t = M.energyOf x.val V := by
  have ht := h.due
  let z : Deadline E := ⟨(x.val,t),x.property,ht⟩
  have h₀ : Collapse M x.val (0:E) t ((physical_graph (E := E) M).choose (z,0)) :=
    ((physical_graph M).choose_spec.2 z 0 _).mpr rfl
  obtain ⟨F,hF⟩ := M.exists_euler
  have hq := (F.triangle_iff _).mpr x.property
  rw [energy,dite_eq_left ht,M.energy_eq hF,M.energy_eq hF]
  rw [(direct_time F.frame hq ht).unique (h₀.project hF) (h.project hF)]

theorem joint : Continuous (fun z : Placement E × Ioi (0:ℝ) => energy M z.1 z.2) := by
  let g (z : Placement E × Ioi (0:ℝ)) : Deadline E :=
    ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  have hg : Continuous g := by
    exact ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hc := (physical_graph (E := E) M).choose_spec.1.comp
    (hg.prodMk (continuous_const (y := (0:E))))
  have hs : Continuous (M.spread (E := E)) := by
    unfold Masses.spread Masses.relative
    fun_prop
  refine Continuous.congr (((hs.comp hc).div_const 2).sub
    ((binding_cont M).comp continuous_fst)) ?_
  intro z
  rw [energy,dite_eq_left (show 0 < z.2.val from z.2.property)]
  rfl

lemma cont (x : Placement E) : ContinuousOn (energy M x) (Ioi 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (joint M).comp (continuous_const.prodMk continuous_id)

theorem agrees (x : Placement E) {F : Gaps} (hF : M.Represents F)
    {R : ℝ → Euler.Path E} (A : Schedule F.frame (F.project x.val).1 (F.project x.val).2 R)
    {t : ℝ} (ht : 0 < t) : energy M x t = energyCurve F.frame R t := by
  have h : DirectLaunch F.frame (F.project x.val).1 (F.project x.val).2 t
      (-(R t).v t,-(R t).w t) := ⟨_,A.valid _ ht,A.x _ ht,A.y _ ht,rfl⟩
  rw [at_time M (h.place hF 0),M.energy_eq hF,M.project_place]
  exact (launch_values (D := F.frame) (A.x _ ht) (A.y _ ht)).1

/-- Far to the right, there are negative energies arbitrarily close to zero. -/
theorem slow (x : Placement E) {e L : ℝ} (he : e < 0) (hl : 0 < L) :
    ∃ t > L, e < energy M x t ∧ energy M x t < 0 := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨R,A⟩ := schedule_exists F.frame ((F.triangle_iff _).mpr x.property)
  obtain ⟨t,ht,_,ha,hb⟩ := A.small_negative (neg_pos.mpr he) hl
  rw [neg_neg] at ha
  refine ⟨t,ht,?_⟩
  rw [agrees M x h A (hl.trans ht)]
  exact ⟨ha,hb⟩

end Placement
end ThreeBody
