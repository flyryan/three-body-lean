module

public import ThreeBody.FlyAcceleration

/-! # The regularized flow solves both Jacobi equations in physical time -/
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

omit H in
lemma unshift (t : ℝ) (f : Phase → ℂ) {v : ℂ}
    (h : HasDerivAt (fun s => f (z (t+s))) v 0) :
    HasDerivAt (f ∘ z) v t := by
  have hd : HasDerivAt (fun s => f (z (t+s))) v (t-t) := by rw [sub_self];exact h
  simpa only [add_sub_cancel,Function.comp_def] using HasDerivAt.comp_sub_const t t hd

variable {σ : ℝ → ℝ} (hσ : ∀ t, HasDerivAt σ (length (z (σ t)))⁻¹ t)
include hσ

lemma dx (t : ℝ) : HasDerivAt (fun s => base (z (σ s))) (velocity (z (σ t))) t := by
  have hh := H.complete.shift (σ t) 0
  have hx := hh.dx (show (0:ℝ) ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩)
  rw [add_zero] at hx
  rw [← velocity_eq (H.safe _)]
  exact (unshift (z := z) (σ t) base hx).scomp t (hσ t)

lemma du (t : ℝ) : HasDerivAt (fun s => velocity (z (σ s))) (acceleration (z (σ t))) t := by
  have hh := H.complete.shift (σ t) 0
  have hf := (H.complete.conserved (σ t)).1.trans H.lifted
  have hx := hh.velocity_deriv (show (0:ℝ) ∈ Icc 0 0 from ⟨le_rfl,le_rfl⟩)
    (by rw [add_zero];exact H.safe _) (by rw [add_zero];exact hf)
  rw [add_zero] at hx
  have hd := (unshift (z := z) (σ t) velocity hx).scomp t (hσ t)
  rwa [inv_smul_smul₀ (H.safe _).ne'] at hd

lemma dy (t : ℝ) : HasDerivAt (fun s => outer (z (σ s))) (speed (z (σ t))) t := by
  have hx : HasDerivAt (outer ∘ z) (length (z (σ t)) • speed (z (σ t))) (σ t) :=
    (H.complete.deriv _).snd.snd.fst
  have hd := hx.scomp t (hσ t)
  rwa [inv_smul_smul₀ (H.safe _).ne'] at hd

lemma dv (t : ℝ) : HasDerivAt (fun s => speed (z (σ s))) (gravity (z (σ t))) t := by
  have hx : HasDerivAt (speed ∘ z) (length (z (σ t)) • gravity (z (σ t))) (σ t) :=
    (H.complete.deriv _).snd.snd.snd.fst
  have hd := hx.scomp t (hσ t)
  rwa [inv_smul_smul₀ (H.safe _).ne'] at hd

end Voyage

end ThreeBody.Release.Escape.Lift
