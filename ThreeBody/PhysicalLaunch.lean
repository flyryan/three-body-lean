module

public import ThreeBody.LaunchReadings

/-! # Launch theorems directly in the positions and velocities of three bodies -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open Variational (independent)

variable {M : Masses} {F : Gaps} {T t : ℝ}

variable [ProperSpace E] {Q : Bodies E}

/-- Fix positive masses, a noncollinear placement, a center velocity and
any positive travel time. Exactly one physical velocity triple gives a
first total collision then with no earlier alignment. -/
theorem physical_time (M : Masses) (hQ : triangle Q) (b : E) (ht : 0 < T) :
    ∃! V : Bodies E, Collapse M Q b T V := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨z,H,U⟩ := direct_time F.frame ((F.triangle_iff Q).mpr hQ) ht
  refine ⟨_,H.place h b,fun V hv => M.restore_eq F ?_ ?_⟩
  · rw [hv.1,M.center_place]
  rw [M.project_place]
  exact U _ (hv.project h)

omit [ProperSpace E] in
lemma prescribe {a : Bodies E → ℝ} {g : E × E → ℝ}
    (h : M.Represents F) (b : E) (he : ∀ V, a V = g (F.project V)) (r : ℝ)
    (H : ∃! z : ℝ × (E × E), DirectLaunch F.frame (F.project Q).1 (F.project Q).2
      z.1 z.2 ∧ g z.2 = r) :
    ∃! z : ℝ × Bodies E, Collapse M Q b z.1 z.2 ∧ a z.2 = r := by
  obtain ⟨⟨t,v⟩,⟨hv,hr⟩,U⟩ := H
  refine ⟨(t,M.place F b v),⟨hv.place h b,?_⟩,?_⟩
  · change a (M.place F b v) = r
    rw [he,M.project_place]
    exact hr
  rintro ⟨s,w⟩ ⟨hw,hw'⟩
  change a w = r at hw'
  rw [he] at hw'
  have heq : (s,F.project w) = (t,v) := U (s,F.project w) ⟨hw.project h,hw'⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  exact Prod.ext rfl (M.restore_eq F (hw.1.trans (M.center_place F b _).symm)
    (M.project_place F b _).symm)

/-- Prescribe a nonnegative centered energy, without prescribing the time. -/
theorem physical_energy (M : Masses) (hQ : triangle Q) (b : E) {e : ℝ} (he : 0 ≤ e) :
    ∃! z : ℝ × Bodies E, Collapse M Q b z.1 z.2 ∧ M.energyOf Q z.2 = e := by
  obtain ⟨F,h⟩ := M.exists_euler
  exact prescribe h b (M.energy_eq h Q) e (direct_energy F.frame ((F.triangle_iff Q).mpr hQ) he)

/-- Prescribe a nonnegative value of minus half the initial derivative of
the centered moment of inertia, without prescribing energy or time. -/
theorem physical_dilation (M : Masses) (hQ : triangle Q) (b : E) {d : ℝ} (hd : 0 ≤ d) :
    ∃! z : ℝ × Bodies E, Collapse M Q b z.1 z.2 ∧ M.inward Q z.2 = d := by
  obtain ⟨F,h⟩ := M.exists_euler
  exact prescribe h b (M.inward_eq h Q) d (direct_dilation F.frame ((F.triangle_iff Q).mpr hQ) hd)

/-- The same negative energy can have two different physical launches.
The interval immediately below zero is allowed to depend on the masses
and the initial positions. Nothing here rules out further launches. -/
theorem physical_negative (M : Masses) (hQ : triangle Q) (b : E) :
    ∃ e₀ < (0:ℝ), ∀ e ∈ Ioo e₀ 0, ∃ (t s : ℝ) (V W : Bodies E),
      t < s ∧ V ≠ W ∧ Collapse M Q b t V ∧ Collapse M Q b s W ∧
      M.energyOf Q V = e ∧ M.energyOf Q W = e := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨e₀,h₀,H⟩ := negative_interval F.frame ((F.triangle_iff Q).mpr hQ)
  refine ⟨e₀,h₀,fun e he => ?_⟩
  obtain ⟨t,s,v,w,hl,hne,hv,hw,he₁,he₂⟩ := H e he
  refine ⟨t,s,_,_,hl,?_,hv.place h b, hw.place h b,?_,?_⟩
  · intro heq
    have h' := congrArg F.project heq
    rw [M.project_place,M.project_place] at h'
    exact hne h'
  · rw [M.energy_eq h,M.project_place]
    exact he₁
  rw [M.energy_eq h,M.project_place]
  exact he₂

abbrev Deadline (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {z : Bodies E × ℝ // triangle z.1 ∧ 0 < z.2}

/-- For fixed masses, all three initial velocities vary continuously with
the entire triangle, time to collision and center-of-mass velocity. -/
theorem physical_graph (M : Masses) :
    ∃ f : Deadline E × E → Bodies E, Continuous f ∧
      ∀ z : Deadline E, ∀ b V, Collapse M z.val.1 b z.val.2 V ↔ V = f (z,b) := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨g,hg,H⟩ := launch_graph (E := E) F.frame
  let req (z : Deadline E) : Request E :=
    ⟨(F.project z.val.1,z.val.2),(F.triangle_iff z.val.1).mpr z.property.1,z.property.2⟩
  have hc : Continuous req := by
    exact ((F.project_cont.comp continuous_subtype_val.fst).prodMk
      continuous_subtype_val.snd).subtype_mk _
  refine ⟨fun w => M.place F w.2 (g (req w.1)),
    (M.place_cont F).comp (continuous_snd.prodMk (hg.comp (hc.comp continuous_fst))),?_⟩
  intro z b V
  constructor
  · intro hv
    exact M.restore_eq F (hv.1.trans (M.center_place F b _).symm)
      (((H (req z) _).mp (hv.project h)).trans (M.project_place F b _).symm)
  rintro rfl
  exact ((H (req z) _).mpr rfl).place h b

end ThreeBody
