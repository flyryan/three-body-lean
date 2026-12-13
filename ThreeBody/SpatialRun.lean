module

public import ThreeBody.SpatialContact
public import ThreeBody.SpaceEnergy

/-! # Propagation of all four constraints for every initial lift -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

lemma frozen {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : ℝ → A} (h : ∀ t, HasDerivAt f 0 t) (h₀ : f 0 = 0) (t : ℝ) : f t = 0 :=
  (is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0).trans h₀

lemma Full.with_constraints (h : Full M e z) (h₀ : Valid M e (z 0)) : Run M e z := by
  have hf (s : ℝ) : HasDerivAt z (β M e (z s) • field M e (z s)) s := (h s).2
  refine ⟨h,fun t => ⟨?_,?_,?_,?_⟩⟩
  · exact frozen (fun s => K_deriv (h s).1 (hf s)) h₀.energy t
  · exact frozen (fun s => closure_deriv (h s).1 (hf s)) h₀.closed t
  · exact frozen (fun s => fiber_deriv (h s).1 (hf s)) h₀.horizontal t
  · exact frozen (fun s => gauge_deriv (h s).1 (hf s)) h₀.balanced t

theorem unique_run (hp : 0 < R p) (h : Valid M e p) :
    ∃! z : ℝ → Phase, z 0 = p ∧ Run M e z := by
  obtain ⟨z,⟨hz,hf⟩,_⟩ := complete_flow M e hp
  exact ⟨z,⟨hz,hf.with_constraints (hz.symm ▸ h)⟩,
    fun _ hh => hh.2.full.unique hf (hh.1.trans hz.symm)⟩

end ThreeBody.Space
