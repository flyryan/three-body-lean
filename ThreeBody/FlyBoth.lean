module

public import ThreeBody.FlyUpgrade

/-! # Protecting both ends of the same flight and removing finite collisions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z w : ℝ → Phase} {p q : Phase} {L R A B C δ : ℝ}

variable {P : Phase → Prop}

lemma access.open_at (H : access d p) : ∀ᶠ q in 𝓝 p, access d q :=
  reaches.open_at H fun _ h => h.open_at

lemma mirrored {P : Phase → Prop} (h : ∀ᶠ q in 𝓝 (mirror p), P q) :
    ∀ᶠ q in 𝓝 p, P (mirror q) := mirror_cont.continuousAt.eventually h

theorem both_ends (hd : 0 < d) (hf : Constraints p) (h₁ : access d p)
    (h₂ : access d (mirror p)) (hp : ∀ᶠ q in 𝓝 p, P q) :
    ∃ a, P a ∧ Constraints a ∧ locked d a ∧ locked d (mirror a) := by
  have hx := eventually_eventually_nhds.mpr hp
  obtain ⟨b,⟨hb,hb'⟩,hc,hl⟩ := h₁.improve hd hf (hx.and (mirrored h₂.open_at))
  have hr : ∀ᶠ x in 𝓝 (mirror b), P (mirror x) ∧ locked d (mirror x) :=
    mirrored (by rw [mirror_mirror];exact hb.and hl.open_at)
  obtain ⟨a,⟨ha,ha'⟩,hg,h⟩ := hb'.improve hd hc.mirror hr
  exact ⟨_,ha,hg.mirror,ha',by rw [mirror_mirror];exact h⟩

lemma chart_rate (hc : Constraints p) (hp : 0 < (root p).re) :
    startRate (project p) = rate p := by
  have hs := hc.spin_zero
  unfold spin at hs
  rw [area] at hs
  rw [project_eq]
  apply Complex.ext
  · rfl
  change ((root p).im * (rate p).re - 2/3 * area (outer p) (speed p)) / (root p).re =
    (rate p).im
  rw [div_eq_iff hp.ne']
  linarith only [hs]

lemma chart_recovers (hc : Constraints p) (hp : 0 < (root p).re) : initial (project p) = p := by
  have he := hc.defect_one
  have hn : root p ≠ 0 := fun h => hp.ne' (by rw [h];rfl)
  have hh : (‖rate p‖^2 - 1) / ‖root p‖^2 = innerEnergy p := by
    rw [div_eq_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))]
    unfold defect length at he
    linarith only [he]
  rw [initial,chart_rate hc hp,project_eq]
  exact congrArg (fun b => (root p,rate p,outer p,speed p,b)) hh

lemma clean_nearby (hc : Constraints p) (hp : 0 < (root p).re)
    (hP : ∀ᶠ q in 𝓝 p, P q) :
    ∃ a, Constraints a ∧ project a ∈ avoided ∧ P a := by
  have hr : 0 < (project p).1.re := hp
  have hz : ∀ᶠ c in 𝓝 (project p), P (initial c) :=
    (chart_cont hr).eventually (by rw [chart_recovers hc hp]; exact hP)
  have hh : Continuous (fun c : Coordinates => c.1.re) := by fun_prop
  obtain ⟨c,ha,hb,hd⟩ := dense_avoidance.inter_nhds_nonempty
    (hz.and (hh.continuousAt.eventually (lt_mem_nhds hr)))
  exact ⟨initial c,⟨initial_defect hd,initial_spin hd⟩,by rw [project_initial];exact ha,hb⟩

end ThreeBody.Release.Escape.Lift
