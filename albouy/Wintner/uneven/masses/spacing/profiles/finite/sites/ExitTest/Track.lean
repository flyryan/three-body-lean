module

public import ExitTest.Finite
public import ExitTest.Leading

@[expose] public section
noncomputable section
namespace ExitTest

open Set Filter Topology MvPolynomial
variable {σ : Type}

abbrev flow (g : σ → Poly σ) : FieldLaw σ := mkDerivation ℚ g

/-- The three coordinate checks are comparison with the prescribed
trace, the chain rule on the physical tail and the logarithmic derivative
rule on the boundary. -/
structure Track (g : σ → Poly σ) (z : ℝ → σ → ℝ) (a : σ → Polynomial ℝ) : Prop where
  matchAt : ∀ i, Lead (fun t => z t i) (a i)
  drift : ∀ i, ∀ᶠ t in atTop,
    HasDerivAt (fun x => z x i) (aeval (z t) (g i)/t) t
  edge : ∀ i, Polynomial.derivative (a i) = aeval a (g i)

variable {g : σ → Poly σ} {z : ℝ → σ → ℝ} {a : σ → Polynomial ℝ}
namespace Track
variable (c : Track g z a)
include c

lemma lead (p : Poly σ) : Lead (fun t => aeval (z t) p) (aeval a p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    simp only [aeval_C,Polynomial.algebraMap_apply]
    exact Lead.fixed _
  | add p q h k =>
    simp only [map_add]
    exact h.add k
  | mul_X p i h =>
    simp only [map_mul,aeval_X]
    exact h.mul (c.matchAt i)

omit c in
lemma apply_C (x : ℚ) : flow g (C x)=0 :=
  (flow g).map_algebraMap x

lemma rules (p : Poly σ) :
    Polynomial.derivative (aeval a p) = aeval a (flow g p) := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    simp only [apply_C,aeval_C,Polynomial.algebraMap_apply,Polynomial.derivative_C,map_zero]
  | add p q h k =>
    simp only [map_add,h,k]
  | mul_X p i h =>
    simp only [map_mul,Polynomial.derivative_mul,h,Derivation.leibniz,smul_eq_mul,
      map_add,aeval_X,c.edge,flow,mkDerivation_X]
    ring

lemma physical (p : Poly σ) : ∀ᶠ t in atTop, HasDerivAt
    (fun x => aeval (z x) p) (aeval (z t) (flow g p)/t) t := by
  induction p using MvPolynomial.induction_on with
  | C x =>
    simp only [apply_C,aeval_C,map_zero,zero_div]
    exact Eventually.of_forall fun t => hasDerivAt_const t _
  | add p q h k =>
    filter_upwards [h,k] with t e f
    simp only [map_add,add_div]
    exact e.fun_add f
  | mul_X p i h =>
    filter_upwards [h,c.drift i] with t e f
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,map_add,aeval_X,flow,mkDerivation_X]
    convert e.fun_mul f using 1
    unfold flow
    ring

def asModel {s : Poly σ} (h : ∀ᶠ t in atTop, aeval (z t) s=t⁻¹) : Model (flow g) s where
  eval t := (aeval (z t)).toRingHom
  clock := h
  diff := c.physical
  trace := (aeval a).toRingHom
  vanish p := (c.lead p).zero
  stable p k := by
    change aeval a p = 0 at k
    change aeval a (flow g p) = 0
    rw [←c.rules,k,map_zero]
  slow p := (c.lead p).slow

end Track

end ExitTest
