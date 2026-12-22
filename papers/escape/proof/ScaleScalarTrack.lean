import ScaleScalarIteration

/-! A nonzero pivot stays nonzero at every speed transcendental over the input field. -/
namespace Three.ScaleScalar
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial
variable {K : Subfield ℝ} {α : Type} {m : Data} {e : Edge} {n : ℕ} {c : Fin n → ℝ}
open Sampled
open ScaleRay ScaleField
variable {q v : Point} {x : ℝ} {ι : Type} [Fintype ι]

def Track (K : Subfield ℝ) (u : ℝ → ℝ) :=
  ∃ p : Polynomial K, ∀ t : ℝ, 0 < t → Polynomial.aeval t p = u t

namespace Track

variable {u w : ℝ → ℝ}

theorem constant (g : x ∈ K) : Track K (fun _ => x) :=
  ⟨Polynomial.C (⟨x,g⟩ : K),fun _ _ => Polynomial.aeval_C _ _⟩

theorem param (K : Subfield ℝ) : Track K (fun t => t) :=
  ⟨Polynomial.X,fun _ _ => Polynomial.aeval_X _⟩

theorem change (h : Track K u) (e : ∀ t, 0 < t → u t = w t) : Track K w := by
  obtain ⟨p,g⟩ := h
  exact ⟨p,fun t b => (g t b).trans (e t b)⟩

theorem add (h : Track K u) (j : Track K w) : Track K (fun t => u t+w t) := by
  obtain ⟨p,g⟩ := h
  obtain ⟨q,b⟩ := j
  exact ⟨p+q,fun t a => by rw [map_add,g t a,b t a]⟩

theorem mul (h : Track K u) (j : Track K w) : Track K (fun t => u t*w t) := by
  obtain ⟨p,g⟩ := h
  obtain ⟨q,b⟩ := j
  exact ⟨p*q,fun t a => by rw [map_mul,g t a,b t a]⟩

theorem neg (h : Track K u) : Track K (fun t => -u t) := by
  obtain ⟨p,g⟩ := h
  exact ⟨-p,fun t a => by rw [map_neg,g t a]⟩

theorem sub (h : Track K u) (j : Track K w) : Track K (fun t => u t-w t) := by
  simpa only [sub_eq_add_neg] using h.add j.neg

theorem survives (h : Track K u) (a : 0 < x) (b : Transcendental K x)
    {t : ℝ} (j : 0 < t) (k : u t ≠ 0) : u x ≠ 0 := by
  intro e
  obtain ⟨p,g⟩ := h
  have z := transcendental_iff.mp b p ((g x a).trans e)
  apply k
  rw [←g t j,z,map_zero]

end Track

end
end Three.ScaleScalar
