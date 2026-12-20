import ClocksFinal

/-! Linearity after evaluating the formal time derivatives at an ordinary launch. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open Sampled MvPolynomial
variable {ι : Type} [Fintype ι] {n : ℕ} {m : Data} {r : Snapshot}


def linear (f : ι → Sampled.Poly n) (a : ι → ℝ) : Sampled.Poly n :=
  ∑ i, C (a i) * f i

theorem linear_eval (t : ℝ) (z : Fin n → Snapshot) (f : ι → Sampled.Poly n) (a : ι → ℝ) :
    point t z (linear f a) = (fun i => point t z (f i)) ⬝ᵥ a := by
  simp only [linear, point, map_sum, map_mul, eval_C, dotProduct, mul_comm]

theorem along_jet {p v : ℝ → Triple} {I : Set ℝ} {s : ℝ}
    (h : m.CartesianMotion I p v) (c : Fin n → ℝ) (f : ι → Sampled.Poly n) (a : ι → ℝ)
    (k : ℕ) {t : ℝ} (g : t ∈ times I s c) :
    watch p v s c t ((D m c)^[k] (linear f a)) =
      ∑ i, a i * watch p v s c t ((D m c)^[k] (f i)) := by
  induction k generalizing t with
  | zero =>
    simp only [Function.iterate_zero_apply,watch,linear_eval,dotProduct,mul_comm]
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    have e : HasDerivAt
        (fun y => ∑ i, a i * watch p v s c y ((D m c)^[k] (f i)))
        (∑ i, a i * watch p v s c t (D m c ((D m c)^[k] (f i)))) t :=
      HasDerivAt.fun_sum (A:=fun i y => a i * watch p v s c y ((D m c)^[k] (f i)))
        (fun i _ => (follows h s c t g _).const_mul (a i))
    apply (follows h s c t g _).unique
    apply e.congr_of_eventuallyEq
    filter_upwards [(times_open h.op).eventually_mem g] with y l
    exact ih l

/-- The chosen polynomial representative of a derivative need not be linear.
Its values at valid launches are linear, by actual local existence. -/
theorem holds_linear (a : m.Valid r) (c : Fin n → ℝ) (f : ι → Sampled.Poly n) (w : ι → ℝ) :
    holds m c (linear f w) r ↔
      ∀ k : ℕ, (fun i => point (n:=n) 0 (fun _ => r) ((D m c)^[k] (f i))) ⬝ᵥ w = 0 := by
  rcases r with ⟨p,v⟩
  obtain ⟨I,q,u,H,e,d,h⟩ := m.local_existence a
  subst p v
  unfold holds JetPath.flat
  apply forall_congr'
  intro k
  have b := along_jet h c f w k (zero_mem H c)
  rw [origin] at b
  rw [b]
  simp only [dotProduct,mul_comm]

end
end Three.ScaleRay
