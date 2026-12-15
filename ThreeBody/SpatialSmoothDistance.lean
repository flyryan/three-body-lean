module

public import ThreeBody.SpatialSmoothModel

/-! # Finite-time growth of a difference while both trajectories stay close -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Slow.Variation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {x y v : X} {w η ε δ B K L M R : ℝ} {F : X → X} {z : ℝ → ℝ → X}
  {k l b T s t : ℝ}
variable {g h f : ℝ → X}

/-- Both trajectories must solve the same autonomous equation through
the endpoint. -/
def Solves (F : X → X) (g : ℝ → X) (T : ℝ) :=
  ∀ t ∈ Icc 0 T, HasDerivAt g (F (g t)) t

lemma Solves.continuous (h : Solves F g T) : ContinuousOn g (Icc 0 T) :=
  fun t ht => (h t ht).continuousAt.continuousWithinAt

lemma Models.lipschitz (h : Models F x δ 1 K)
    (hu : y ∈ Metric.ball x δ) (hv : v ∈ Metric.ball x δ) :
    ‖F y - F v‖ ≤ (K+1)*‖y-v‖ := by
  obtain ⟨A,hA,hb⟩ := h
  have h₁ := (A.le_opNorm (y-v)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  linarith only [hb _ hu _ hv,h₁,norm_sub_norm_le (F y-F v) (A (y-v))]

variable {x₀ : ℝ → X}

lemma distance (hF : ∀ t ∈ Icc 0 T, Models F (x₀ t) δ 1 K)
    (hg : Solves F g T) (hh : Solves F h T)
    (ht : t ∈ Icc 0 T)
    (h₁ : ∀ s ∈ Ico 0 t, g s ∈ Metric.ball (x₀ s) δ)
    (h₂ : ∀ s ∈ Ico 0 t, h s ∈ Metric.ball (x₀ s) δ) :
    ‖g t-h t‖ ≤ ‖g 0-h 0‖*exp ((K+1)*t) := by
  let w := fun u => g u-h u
  let v := fun u => F (g u)-F (h u)
  have he (s : ℝ) (hs : s ∈ Ico 0 t) : s ∈ Icc 0 T := ⟨hs.1,hs.2.le.trans ht.2⟩
  have hw : ContinuousOn w (Icc 0 t) :=
    (hg.continuous.sub hh.continuous).mono (Icc_subset_Icc le_rfl ht.2)
  have hx := norm_le_gronwallBound_of_norm_deriv_right_le
    (K:=K+1) (f':=v) (ε:=0) hw (fun s hs =>
      ((hg s (he s hs)).sub (hh s (he s hs))).hasDerivWithinAt)
    le_rfl (fun s hs => by
      rw [add_zero]
      exact (hF s (he s hs)).lipschitz (h₁ s hs) (h₂ s hs)) t (right_mem_Icc.mpr ht.1)
  rwa [sub_zero,gronwallBound_ε0] at hx

end Tidal.Shooting.Slow.Variation

end ThreeBody.Space
