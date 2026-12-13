module

public import ThreeBody.EscapeOpenChange

/-! # A relatively open physical set covers a neighborhood of each of its shapes -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology

namespace ThreeBody.Release.Escape

open scoped RealInnerProductSpace

variable {M : Masses} {E ε a b k d r : ℝ} {p z : Lift.Phase}

namespace ShapePatch
variable {P : Start} {x u y v c : ℂ} {s : Space3}

variable {O : Set Start}

theorem project_near (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hO : IsOpen O) (hP : P ∈ O ∩ surface M E) :
    ∀ᶠ s in 𝓝 (bodyShape P.1), ‖s‖ = 1 →
      ∃ Q ∈ O ∩ surface M E, bodyShape Q.1 = s := by
  have hd := ordinary_denominator hP.2.1
  have hj : Continuous (fun s : Space3 => 1+s 0) :=
    continuous_const.add (PiLp.continuous_apply _ _ _)
  have hne := (hj.tendsto (bodyShape P.1)).eventually (eventually_ne_nhds hd)
  have hr : Tendsto (fun s => ratio s - ratio (bodyShape P.1)) (𝓝 (bodyShape P.1))
      (𝓝 (0:ℂ)) := by
    simpa only [sub_self] using (ratio_cont hd).tendsto.sub
      (tendsto_const_nhds (x := ratio (bodyShape P.1)))
  obtain ⟨hv,hg⟩ := vary_near h₂ h₃ hE hP.2
  have hh := hv.eventually (hO.eventually_mem hP.1)
  filter_upwards [hr.eventually (hh.and hg),hne] with s hs hn hu
  refine ⟨_,⟨hs.1,hs.2.2⟩,?_⟩
  rw [vary_shape hP.2.1 hs.2.1,add_sub_cancel,inverse hu hn]

/-- A shape neighborhood in the usual metric on the unit sphere. -/
theorem contains_ball (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hO : IsOpen O) (hP : P ∈ O ∩ surface M E) :
    ∃ ρ > 0, ∀ s : Space3, ‖s‖ = 1 → dist s (bodyShape P.1) < ρ →
      ∃ Q ∈ O ∩ surface M E, bodyShape Q.1 = s := by
  obtain ⟨ρ,hρ,hs⟩ := Metric.mem_nhds_iff.mp (project_near h₂ h₃ hE hO hP)
  exact ⟨ρ,hρ,fun s hu h => hs (Metric.mem_ball.mpr h) hu⟩

/-- In particular the family contains a two-real-parameter disk with
pairwise distinct oriented shapes even after quotienting by direct similarities. -/
theorem distinct (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hO : IsOpen O) (hP : P ∈ O ∩ surface M E) :
    ∃ ρ > 0, ∃ f : ℂ → Start, f 0 = P ∧ ContinuousAt f 0 ∧
      (∀ c ∈ Metric.ball (0:ℂ) ρ, f c ∈ O ∩ surface M E) ∧
      Set.InjOn (fun c => bodyShape (f c).1) (Metric.ball (0:ℂ) ρ) := by
  obtain ⟨hv,hg⟩ := vary_near h₂ h₃ hE hP.2
  have hh := hv.eventually (hO.eventually_mem hP.1)
  obtain ⟨ρ,hρ,hs⟩ := Metric.mem_nhds_iff.mp (hh.and hg)
  have he := vary_zero h₂ h₃ hE hP.2
  refine ⟨ρ,hρ,vary M E P,he,by rwa [ContinuousAt,he],fun c hc => ⟨(hs hc).1,(hs hc).2.2⟩,?_⟩
  intro x hx y hy heq
  change bodyShape (vary M E P x).1 = bodyShape (vary M E P y).1 at heq
  rw [vary_shape hP.2.1 (hs hx).2.1,vary_shape hP.2.1 (hs hy).2.1] at heq
  exact add_left_cancel (normalized_injective heq)

end ShapePatch

/-- The same fixed clearance is valid on a whole open patch of shapes. -/
theorem OpenFamily.shape_patch (H : OpenFamily M E ε) :
    ∃ r > 0, ∃ s : Space3, ‖s‖ = 1 ∧ ∃ ρ > 0, ∀ t : Space3, ‖t‖ = 1 →
      dist t s < ρ → ∃ P : Start, Realized M E ε r P ∧ bodyShape P.1 = t := by
  obtain ⟨r,hr,O,ho,⟨P,hp⟩,h⟩ := H
  obtain ⟨_,_,_,_,G,_⟩ := h P hp
  obtain ⟨ρ,hρ,hb⟩ := ShapePatch.contains_ball G.equal₂ G.equal₃ G.neg ho hp
  refine ⟨r,hr,bodyShape P.1,shape_unit (positive_size hp.2.1),ρ,hρ,?_⟩
  intro t ht hd
  obtain ⟨Q,hQ,hs⟩ := hb t ht hd
  exact ⟨Q,h Q hQ,hs⟩

end ThreeBody.Release.Escape
