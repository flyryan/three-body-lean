module

public import ThreeBody.FlyNewton

/-! # All hypotheses for the ordinary equal-mass problem hold on the same orbit -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

variable {z : ℝ → Phase}
namespace Voyage
variable (H : Voyage d z)
include H

theorem physical_vectors {σ : ℝ → ℝ}
    (h₀ : σ 0 = 0) (hm : StrictMono σ) (hs : Function.Surjective σ)
    (hσ : ∀ t, HasDerivAt σ (length (z (σ t)))⁻¹ t) :
    Jacobi d (energy (z 0)) (fun t => base (z (σ t))) (fun t => velocity (z (σ t)))
      (fun t => outer (z (σ t))) (fun t => speed (z (σ t))) := by
  obtain ⟨R,G⟩ := H.ready
  have hf := hm.monotone.tendsto_atTop_atTop fun b => by
    obtain ⟨a,ha⟩ := hs b
    exact ⟨a,ha.ge⟩
  have hb := hm.monotone.tendsto_atBot_atBot fun b => by
    obtain ⟨a,ha⟩ := hs b
    exact ⟨a,ha.le⟩
  refine ⟨fun t => (H.safe _).trans_eq (base_norm _).symm,
    fun t => (H.complete.valid _).1,fun t => (H.complete.valid _).2,
    H.dx hσ,H.dy hσ,H.du hσ,H.dv hσ,?_,G.energy_lt.trans (by norm_num),?_,
    ?_,?_,?_,?_,fun t => H.close _,H.front.far.comp hf,H.past.comp hb,?_⟩
  · intro t
    have he := H.complete.conserved (σ t)
    exact (energy_recovered (H.safe _) (he.1.trans H.lifted)).trans he.2.2
  · intro t
    exact (spin_recovered (H.safe _)).trans ((H.complete.conserved _).2.1.trans H.balanced)
  · rw [h₀]; exact G.oriented
  · rw [h₀]; exact G.skew
  · rw [h₀,base_norm]; exact G.short_minus
  · rw [h₀,base_norm]; exact G.short_plus
  obtain ⟨L,hL⟩ := H.bounded
  exact ⟨L,fun t => (base_norm _).trans_le (hL _)⟩

theorem ordinary_vectors : ∃ (x u y v : ℝ → ℂ), Jacobi d (energy (z 0)) x u y v := by
  obtain ⟨σ,h₀,hm,hs,hσ⟩ := H.clock
  exact ⟨_,_,_,_,H.physical_vectors h₀ hm hs hσ⟩

end Voyage

end ThreeBody.Release.Escape.Lift
