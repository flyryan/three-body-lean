module

public import ThreeBody.FlyChart
public import ThreeBody.FlyEnds

/-! # A nonempty open set of scalene initial shapes with two escaping ends -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {p : Phase} {R : ℝ}

structure Window (d R : ℝ) (p : Phase) : Prop where
  outward : crosses d R p
  inward : crosses d R (mirror p)
  energy_lt : energy p < -1/30
  short_minus : ‖minus p‖ < length p
  short_plus : ‖plus p‖ < length p

structure Ready (d R : ℝ) (p : Phase) : Prop extends Window d R p where
  oriented : 0 < area (base p) (outer p)
  skew : 0 < ⟪base p,outer p⟫

lemma energy_cont (hp : p ∈ domain) : ContinuousAt energy p := by
  unfold energy
  have hm : ‖minus p‖ ≠ 0 := hp.1.ne'
  have hy : ‖plus p‖ ≠ 0 := hp.2.ne'
  have h₁ : Continuous minus := by unfold minus outer base root; fun_prop
  have h₂ : Continuous plus := by unfold plus outer base root; fun_prop
  unfold innerEnergy speed
  fun_prop (disch := first | exact hm | exact hy)

lemma seed_valid : seed ∈ domain := by
  norm_num [domain,seed,axial,minus,plus,outer,base,root,norm_smul]

lemma seed_window (hd : 0 < d) (hr : 0 < R) :
    ∀ᶠ p in 𝓝 seed, Window d R p := by
  have hc := nearby_cross hd hr
  have hh : ∀ᶠ p in 𝓝 seed, crosses d R (mirror p) :=
    mirror_cont.continuousAt.eventually (by rw [seed_mirror]; exact hc)
  have hl : Continuous length := by unfold length root; fun_prop
  have hm : Continuous minus := by unfold minus outer base root; fun_prop
  have hp : Continuous plus := by unfold plus outer base root; fun_prop
  have h₀ : energy seed < -1/30 := by rw [seed_metrics.1]; norm_num
  filter_upwards [hc,hh,(energy_cont seed_valid).eventually (gt_mem_nhds h₀),
    (isOpen_lt hm.norm hl).mem_nhds seed_metrics.2.1,
    (isOpen_lt hp.norm hl).mem_nhds seed_metrics.2.2] with p h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

lemma scalene_near (ht : 0 < t) :
    ∀ᶠ p in 𝓝 (initial (tilt t)), 0 < area (base p) (outer p) ∧ 0 < ⟪base p,outer p⟫ := by
  have hc : Continuous (fun p => area (base p) (outer p)) := by
    unfold area base root outer
    fun_prop
  have hh : Continuous (fun p => ⟪base p,outer p⟫) := by unfold base root outer; fun_prop
  have ha : 0 < area (base (initial (tilt t))) (outer (initial (tilt t))) := by
    simpa [area,base,root,outer,initial,tilt] using ht
  have hb : 0 < ⟪base (initial (tilt t)),outer (initial (tilt t))⟫ := by
    simpa [Complex.inner,base,root,outer,initial,tilt] using ht
  exact (hc.continuousAt.eventually (lt_mem_nhds ha)).and
    (hh.continuousAt.eventually (lt_mem_nhds hb))

theorem open_launch (hd : 0 < d) (hr : 0 < R) :
    ∃ c : Coordinates, ∀ᶠ q in 𝓝 c, 0 < q.1.re ∧ Ready d R (initial q) := by
  have ht (t : ℝ) : 0 < (tilt t).1.re := by simp [tilt]
  have hc : ContinuousAt (initial ∘ tilt) 0 := (chart_cont (ht _)).comp tilt_cont.continuousAt
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ p in 𝓝 (initial (tilt t)), Window d R p := by
    have h₀ : ∀ᶠ p in 𝓝 ((initial ∘ tilt) 0), Window d R p := by
      rw [Function.comp_apply,tilt_zero]; exact seed_window hd hr
    exact (hc.eventually (eventually_eventually_nhds.mpr h₀)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,h₁,h₂⟩ := (he.and self_mem_nhdsWithin).exists
  have hr' : Continuous (fun q : Coordinates => q.1.re) := by fun_prop
  refine ⟨tilt t,?_⟩
  filter_upwards [hr'.continuousAt.eventually (lt_mem_nhds (ht t)),
    (chart_cont (ht t)).eventually h₁,(chart_cont (ht t)).eventually (scalene_near h₂)]
      with q hq hw ha
  exact ⟨hq,hw,ha.1,ha.2⟩

end ThreeBody.Release.Escape.Lift
