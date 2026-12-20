import Measurements
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! From the algebraic derivation to differentiation along ordinary
real trajectories. All hypotheses are local at a regular time. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial Filter Topology

def sample (q v : Point) : Phase →+* ℝ := eval₂Hom (pick q) v
lemma sample_eq {q : Point} (a : Apart q) (v) : sample q v=atState a v := by
  rw [sample,pick_eq a];rfl

lemma edge_deriv {q : ℝ → Point} {v : Point} {t : ℝ}
    (s : ∀ i, HasDerivAt (fun u => q u i) (v i) t) (e) (i) :
    HasDerivAt (fun u => edgeAt (q u) e i) (edgeAt v e i) t := by
  cases e
  · simp only [at_x];exact s _
  · simp only [at_y];exact s _
  · simp only [at_z,Pi.add_apply,at_x,at_y]
    exact (s _).fun_add (s _)
lemma dist_deriv {q : ℝ → Point} {v : Point} {t : ℝ}
    (s : ∀ i, HasDerivAt (fun u => q u i) (v i) t) (a : Apart (q t)) (e) :
    HasDerivAt (fun u => dist (q u) e)
      ((dist (q t) e)⁻¹*(edgeAt (q t) e ⋆₃ edgeAt v e)) t := by
  have k (i) := (edge_deriv s e i).mul (edge_deriv s e i)
  have d : HasDerivAt (fun u => edgeAt (q u) e ⋆₃ edgeAt (q u) e)
      (2*(edgeAt (q t) e ⋆₃ edgeAt v e)) t := by
    convert ((k 0).add (k 1)).add (k 2) using 1
    · rfl
    · unfold dot3;ring
  have n : edgeAt (q t) e ⋆₃ edgeAt (q t) e≠0 := by
    rw [←square_at,←dist_sq];exact mul_ne_zero (a e) (a e)
  have j := d.sqrt n
  change HasDerivAt (fun u => dist (q u) e)
    (2*(edgeAt (q t) e ⋆₃ edgeAt v e)/(2*dist (q t) e)) t at j
  convert j using 1
  have z := a e
  field_simp

namespace Data
variable (m : Data)

set_option synthInstance.maxHeartbeats 80000 in
lemma phase_generated (B : Subring Phase)
    (c : ∀ a, C (line a)∈B) (x : ∀ i, C (Q i)∈B)
    (l : ∀ e, C (ρ e)∈B) (r : ∀ e, C (recip e)∈B)
    (w : ∀ i, X i∈B) (p : Phase) : p∈B := by
  have cp (p) : C (pos p)∈B := by
    induction p using MvPolynomial.induction_on with
    | C a => exact c a
    | add p q hp hq => rw [map_add pos,map_add (C : domain →+* Phase)];exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul,map_mul];exact B.mul_mem hp (x i)
  induction p using MvPolynomial.induction_on with
  | C a => exact induction_domain (B:=B.comap C) cp l r a
  | add p q hp hq => exact B.add_mem hp hq
  | mul_X p j hp => exact B.mul_mem hp (w j)

def chainRing (r : ℝ → Phase →+* ℝ) (t : ℝ) : Subring Phase where
  carrier := {p | HasDerivAt (fun u => r u p) (r t (m.derivative p)) t}
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero,m.law.zero];exact hasDerivAt_const _ _
  one_mem' := by simp only [Set.mem_ofPred_eq,map_one,m.law.one,map_zero];exact hasDerivAt_const _ _
  neg_mem' := by
    intro a h
    simp only [Set.mem_ofPred_eq,map_neg,m.law.neg]
    exact HasDerivAt.neg h
  add_mem' := by
    intro a b h k
    simp only [Set.mem_ofPred_eq,map_add,m.law.add]
    exact HasDerivAt.add h k
  mul_mem' := by
    intro a b h k
    simp only [Set.mem_ofPred_eq,map_mul,prodD m.law,map_add]
    exact HasDerivAt.mul h k

variable {q v : ℝ → Point} {t : ℝ}

theorem chain_rule (ok : ∀ᶠ u in 𝓝 t, Apart (q u))
    (s : ∀ i, HasDerivAt (fun u => q u i) (v t i) t)
    (g : ∀ i, HasDerivAt (fun u => v u i) (value ok.self_of_nhds (m.forceCoord i)) t)
    (p : Phase) :
    HasDerivAt (fun u => sample (q u) (v u) p)
      (atState ok.self_of_nhds (v t) (m.derivative p)) t := by
  let r := fun u => sample (q u) (v u)
  let B := m.chainRing r t
  have z (u) (h : Apart (q u)) : r u=atState h (v u) := sample_eq h _
  have kt := z t ok.self_of_nhds
  rw [←kt]
  apply phase_generated B _ _ _ _ _ p
  · intro a
    change HasDerivAt (fun u => r u (C (line a))) (r t (m.derivative (C (line a)))) t
    rw [m.Dconst,map_zero]
    exact (hasDerivAt_const t a).congr_of_eventuallyEq
      (ok.mono fun u h => by simp only [z u h,at_C,value_line])
  · intro i
    change HasDerivAt (fun u => r u (C (Q i))) (r t (m.derivative (C (Q i)))) t
    rw [kt,m.Dq,at_X]
    exact (s i).congr_of_eventuallyEq (ok.mono fun u h => by simp only [z u h,at_C,value_Q])
  · intro e
    change HasDerivAt (fun u => r u (C (ρ e))) (r t (m.derivative (C (ρ e)))) t
    rw [kt,m.Dρ,at_radial]
    exact (dist_deriv s ok.self_of_nhds e).congr_of_eventuallyEq
      (ok.mono fun u h => by simp only [z u h,at_C,value_ρ])
  · intro e
    change HasDerivAt (fun u => r u (C (recip e))) (r t (m.derivative (C (recip e)))) t
    rw [kt,m.Dinv,map_neg,map_mul,map_pow,at_C,value_inv,at_radial]
    have e' := (dist_deriv s ok.self_of_nhds e).inv (ok.self_of_nhds e)
    rw [div_eq_mul_inv,←inv_pow,neg_mul,mul_comm] at e'
    exact e'.congr_of_eventuallyEq (ok.mono fun u h => by simp only [z u h,at_C,value_inv,Pi.inv_apply])
  · intro j
    change HasDerivAt (fun u => r u (X j)) (r t (m.derivative (X j))) t
    rw [kt,m.Dv,at_C]
    exact (g j).congr_of_eventuallyEq (ok.mono fun u h => by simp only [z u h,at_X])

#print axioms chain_rule
end Data
end
end Three.RealPhase
