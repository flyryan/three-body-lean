module

public import ThreeBody.EscapeSet

/-! # Continuing a partial flow using compact bounds on each finite time horizon -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Escape

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

variable [FiniteDimensional ℝ E] {F : E → E} {O : Set E} {x : E}
variable (hO : IsOpen O) (hs : ∀ y ∈ O, ContDiffAt ℝ 1 F y) (hx : x ∈ O)
variable (hk : ∀ R : ℝ, 0 < R → ∃ K : Set E, IsCompact K ∧ K ⊆ O ∧
  ∀ {T : ℝ} {z : ℝ → E}, 0 ≤ T → T ≤ R → z 0 = x →
    FlowPiece F (· ∈ O) T z → z T ∈ K)
include hO hs hx hk

lemma flow_to (R : ℝ) (hR : 0 < R) :
    ∃ z : ℝ → E, z 0 = x ∧ FlowPiece F (· ∈ O) R z := by
  let P (T : ℝ) (z : ℝ → E) :=
    0 ≤ T ∧ T ≤ R ∧ z 0 = x ∧ FlowPiece F (· ∈ O) T z
  obtain ⟨K,hc,ho,hb⟩ := hk R hR
  apply bounded_extension (P := P) (L := R) hc
  · obtain ⟨t,ht,h⟩ := flow_near (P := (· ∈ O)) (hs x hx) (hO.mem_nhds hx)
    obtain ⟨z,hz,hz'⟩ := h.self_of_nhds
    have hg : FlowPiece F (· ∈ O) t z := hz'
    exact ⟨0,z,le_rfl,hR.le,hz,hg.prefix ht.le⟩
  · rintro T z ⟨ht,ht',hz,hz'⟩
    exact ⟨ht',hb ht ht' hz hz'⟩
  intro y hy
  obtain ⟨d,hd,h⟩ := flow_near (P := (· ∈ O)) (hs y (ho hy)) (hO.mem_nhds (ho hy))
  refine ⟨d,hd,?_⟩
  filter_upwards [h] with y' hy'
  rintro t z ⟨ht,ht',hz,hz'⟩ he
  obtain ⟨w,hw,hw'⟩ := hy'
  have hh : FlowPiece F (· ∈ O) d w := hw'
  have hh' : FlowPiece F (· ∈ O) (t+d) (splice z w t) :=
    hz'.link (by rw [add_sub_cancel_left]; exact hh) (hw.trans he.symm)
  have h₀ := (before z w ht).trans hz
  rcases le_total R (t+d) with hle|hle
  · exact Or.inl ⟨_,h₀,hh'.prefix hle⟩
  exact Or.inr ⟨_,add_nonneg ht hd.le,hle,h₀,hh'⟩

/-- The returned path has a two-sided derivative at time zero. Its values
at negative times are taken from one ordinary local extension. -/
theorem global_flow :
    ∃ z : ℝ → E, z 0 = x ∧ ∀ T ≥ 0, FlowPiece F (· ∈ O) T z := by
  choose γ h₀ hγ using fun t : ℝ => flow_to hO hs hx hk (|t|+1) (by positivity)
  let z (t : ℝ) := if t < 0 then γ 0 t else γ t t
  have he (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : u ∈ Icc 0 (t+1)) : z u = γ t u := by
    have hi := le_trans hu.2 (add_le_add_left (le_abs_self t) 1)
    have hj : u ≤ |u|+1 := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
    rw [show z u = γ u u by simp [z,not_lt.mpr hu.1]]
    exact ((hγ u).prefix hj).same ((hγ t).prefix hi) hs ((h₀ u).trans (h₀ t).symm)
      (right_mem_Icc.mpr hu.1)
  refine ⟨z,by simp [z,h₀],?_⟩
  intro T _ t ht
  have hu : t ∈ Icc 0 (|t|+1) :=
    ⟨ht.1,(le_abs_self t).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hn : z =ᶠ[𝓝 t] γ t := by
    rcases ht.1.eq_or_lt with h|h
    · subst t
      filter_upwards [ge_mem_nhds (show (0:ℝ) < 0+1 by norm_num)] with u h
      rcases lt_or_ge u 0 with hu'|hu'
      · exact ite_eq_left hu'
      exact he _ le_rfl _ ⟨hu',h⟩
    filter_upwards [Icc_mem_nhds h (lt_add_one t)] with u h'
    exact he t ht.1 u h'
  rw [hn.eq_of_nhds]
  exact ⟨(hγ t _ hu).1,(hγ t _ hu).2.congr_of_eventuallyEq hn⟩

end ThreeBody.Release.Escape
