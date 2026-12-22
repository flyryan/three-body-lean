import ScaleRayPath
import ScaleRayJets

/-! All six coordinates, distances, reciprocals and velocities have the required dependence. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled
variable {ι : Type} {p v : Triple} {a b t : ℝ} {n : ℕ}


def raw (p v : Triple) (a b t : ℝ) : Symbols → ℝ
  | .inl i => a * p.pair i
  | .inr (.inl i) => b * (v.pair i + t * p.pair i)
  | .inr (.inr (.inl i)) => a * RealPhase.dist p.pair (ix i)
  | .inr (.inr (.inr i)) => a⁻¹ * (RealPhase.dist p.pair (ix i))⁻¹

theorem read_raw (p v : Triple) (a b t : ℝ) (h : p.apart) (k : 0 < a) (s : Symbols) :
    observe (relative (times3 a p,times3 b (radial t p v))) (symbols s)
      = raw p v a b t s := by
  have g := (times3 a p).admissible.mpr (apart h k)
  change sample (times3 a p).pair (times3 b (radial t p v)).pair (symbols s) = _
  rw [sample_eq g]
  rcases s with i|i|i|i
  · rw [symbols,at_C,value_Q,pair_scale,Pi.smul_apply,smul_eq_mul,raw]
  · rw [symbols,at_X,pair_scale,pair_add,Pi.smul_apply,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,smul_eq_mul,raw]
  · rw [symbols,at_C,value_ρ,pair_scale, PathForce.dist_smul,abs_of_pos k,raw]
  · rw [symbols,at_C,value_inv,pair_scale, PathForce.dist_smul,abs_of_pos k,raw,
      mul_inv]

theorem raw_formula (p v : Triple) {u w : ℝ → ℝ → ℝ} (a : Coeff u)
    (r : Coeff (fun x y => (u x y)⁻¹)) (b : Coeff w)
    {f : Term ι} (e : Formula f) (j : Symbols) :
    Formula (fun x y z => raw p v (u x y) (w x y) (f x y z) j) := by
  rcases j with i|i|i|i
  · exact (Formula.base a).mul (.const _)
  · exact (Formula.base b).mul ((Formula.const _).add (e.mul (.const _)))
  · exact (Formula.base a).mul (.const _)
  · exact (Formula.base r).mul (.const _)

theorem Formula.eval {u : ℝ → ℝ → (ι → ℝ) → Sampled.Var n → ℝ}
    (h : ∀ j, Formula (fun x y z => u x y z j)) (P : Sampled.Poly n) :
    Formula (fun x y z => MvPolynomial.eval (u x y z) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact .const _
  | add p q a b => simp only [map_add]; exact a.add b
  | mul_X p i a => simp only [map_mul,eval_X]; exact a.mul (h i)

end
end Three.ScaleRay
