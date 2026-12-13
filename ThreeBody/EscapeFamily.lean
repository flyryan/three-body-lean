module

public import ThreeBody.FlyFamily

/-! # A relatively open family of complete ordinary flybys at each prescribed energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology
namespace ThreeBody.Release.Escape
variable {M : Masses} {E ε : ℝ}

/-- A single positive clearance works throughout a relatively open,
nonempty set of initial data on the centered zero-spin energy surface.
Body three escapes with a nonzero limiting velocity at both ends. -/
theorem robust (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hε : 0 < ε) : OpenFastFamily M E ε :=
  open_fast_family h₂ h₃ hE hε Lift.neighborhoods

/-- Every starting shape in this spherical patch occurs, with the same
minimum separation bound, angular tolerance, masses and energy. -/
theorem shape_region (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hε : 0 < ε) :
    ∃ r > 0, ∃ s : Space3, ‖s‖ = 1 ∧ ∃ ρ > 0, ∀ t : Space3, ‖t‖ = 1 →
      dist t s < ρ → ∃ P : Start, FastRealized M E ε r P ∧ bodyShape P.1 = t :=
  (robust h₂ h₃ hE hε).shape_patch

theorem distinct_starts (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hε : 0 < ε) :
    ∃ r > 0, ∃ ρ > 0, ∃ f : ℂ → Start, ContinuousAt f 0 ∧
      (∀ c ∈ Metric.ball (0:ℂ) ρ, FastRealized M E ε r (f c)) ∧
      Set.InjOn (fun c => bodyShape (f c).1) (Metric.ball (0:ℂ) ρ) :=
  (robust h₂ h₃ hE hε).distinct

/-- All requirements of the almost-isosceles family theorem stated on
the original physical variables, including both shape and speed limits. -/
theorem family (h₂ : M.m₂ = M.m₁) (h₃ : M.m₃ = M.m₁) (hE : E < 0)
    (hε : 0 < ε) :
    ∃ r > 0, ∃ O : Set Start, IsOpen O ∧ (O ∩ surface M E).Nonempty ∧
      ∀ P ∈ O ∩ surface M E, ∃ q w : ℝ → Bodies ℂ, q 0 = P.1 ∧ w 0 = P.2 ∧
        Physical M E ε q w ∧ Floor r q ∧
        bodyShape (q 0) ∉ isoscelesSet ∧
        Tendsto (fun t => bodyShape (q t)) atBot (𝓝 binaryPoint) ∧
        Tendsto (fun t => bodyShape (q t)) atTop (𝓝 binaryPoint) ∧
        Ballistic q w atBot ∧ Ballistic q w atTop := by
  obtain ⟨r,hr,O,ho,hn,h⟩ := robust h₂ h₃ hE hε
  refine ⟨r,hr,O,ho,hn,fun P hp => ?_⟩
  obtain ⟨q,w,hq,hw,H,hf,h₁,h₂'⟩ := h P hp
  exact ⟨q,w,hq,hw,H,hf,H.scalene_start,H.shape_limits.1,H.shape_limits.2,h₂',h₁⟩

end ThreeBody.Release.Escape
