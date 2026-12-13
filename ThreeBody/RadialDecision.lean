module

public import ThreeBody.EquilateralCount

/-! # Deciding direct collapse from radial data or from an equilateral start -/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody.Sundman
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
variable {M : Masses} {Q V : Bodies E} {c : ℝ}

/-- At negative energy either radial sign works for an equilateral start.
This includes the launch from relative rest. -/
theorem radial_negative (hq : triangle Q) (heq : Uniform.equilateral Q)
    (he : M.energyOf Q V < 0) (hr : Radial Q V c) :
    ∃ T, Collapse M Q (M.center V) T V := by
  let x : Placement E := ⟨Q,hq⟩
  have hi := Placement.size_pos M x
  have hlo : -M.binding Q ≤ M.energyOf Q V := by
    rw [Masses.energyOf,hr.kinetic]
    linarith only [mul_nonneg (sq_nonneg c) hi.le]
  rcases hlo.eq_or_lt with hh|hh
  · obtain ⟨⟨t,W⟩,⟨G,hg⟩,_⟩ := equilateral_rest M hq heq (M.center V)
    change Collapse M Q (M.center V) t W at G
    change M.energyOf Q W = -M.binding Q at hg
    unfold Masses.energyOf at hg hh
    have hw : Radial Q W 0 := Radial.of_rest (show M.spread W ≤ 0 by linarith only [hg])
    have hv : Radial Q V 0 := Radial.of_rest (show M.spread V ≤ 0 by linarith only [hh])
    exact ⟨t,(hw.unique hv G.1) ▸ G⟩
  have hm := Placement.equilateral_floor M x heq
  obtain ⟨s,u,A,B,_,_,hne,ha,hb,h₁,h₂⟩ :=
    Placement.two_launches M x (M.center V)
      (show M.energyOf Q V ∈ Ioo (Placement.leastEnergy M x) 0 from ⟨hm.trans_lt hh,he⟩)
  rcases hr.two (ha.radial_of_equilateral hq heq) (hb.radial_of_equilateral hq heq)
    hi ha.1.symm hb.1.symm h₁.symm h₂.symm hne with h|h
  · subst A
    exact ⟨s,ha⟩
  subst B
  exact ⟨u,hb⟩

/-- Complete direct test for velocities already known to be proportional
to the initial relative positions. No search in time or velocity. -/
theorem radial_decision (M : Masses) (hq : triangle Q) (hr : Radial Q V c) :
    (∃ T, Collapse M Q (M.center V) T V) ↔
      Uniform.equilateral Q ∧ (M.energyOf Q V < 0 ∨ 0 < c) := by
  constructor
  · rintro ⟨t,H⟩
    refine ⟨H.equilateral_of_radial hq hr,or_iff_not_imp_left.mpr fun hn => ?_⟩
    have h := (of_direct H).contracts (H.equilateral_of_radial hq hr) (not_lt.mp hn)
    have hi := size_pos M (ordinary_triangle M hq)
    exact (hr.rate_eq hi) ▸ (explicit_rate M hi h).1
  rintro ⟨heq,h|h⟩
  · exact radial_negative hq heq h hr
  rcases lt_or_ge (M.energyOf Q V) 0 with he|he
  · exact radial_negative hq heq he hr
  exact direct_of_contracts hq heq he ⟨c,h,hr⟩

theorem rest_decision (M : Masses) (hq : triangle Q)
    (ha : leftGap V = 0) (hb : rightGap V = 0) :
    (∃ T, Collapse M Q (M.center V) T V) ↔ Uniform.equilateral Q := by
  have hr : Radial Q V 0 := by simp [Radial,ha,hb]
  have hh : M.energyOf Q V < 0 := by
    have h := (Placement.lower_bound M (⟨Q,hq⟩ : Placement E)).trans_lt
      (Placement.minimizes M ⟨Q,hq⟩).2.1
    rw [Masses.energyOf,hr.kinetic]
    simpa using h
  rw [radial_decision M hq hr]
  simp [hh]

/-- The right side contains only the initial positions, velocities,
masses and gravity. At negative energy this class excludes earlier lineups. -/
theorem direct_equilateral_test (M : Masses) (hq : triangle Q)
    (heq : Uniform.equilateral Q) :
    (∃ T, Collapse M Q (M.center V) T V) ↔
      Radial Q V (rate M Q V) ∧ (M.energyOf Q V < 0 ∨ 0 < rate M Q V) := by
  constructor
  · rintro ⟨t,H⟩
    have hr := H.radial_of_equilateral hq heq
    exact ⟨hr,((radial_decision M hq hr).mp ⟨t,H⟩).2⟩
  exact fun h => (radial_decision M hq h.1).mpr ⟨heq,h.2⟩

end ThreeBody.Sundman
