module

public import LineOpen.Theorem
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}

open MvPolynomial
open scoped NNRat

def cube {n : ℕ} (S : Finset ℝ) : Finset (Fin n→ℝ) :=
  Fintype.piFinset (fun _=>S)

def zeros (P : Equation) (S : Finset ℝ) :=
  (cube (n:=3) S).filter (fun x=>aeval x P=0)

def degree (P : Equation) : ℕ := (P.map (algebraMap ℚ ℝ)).totalDegree

lemma finite_count (p : Equation) (hp : p≠0) (S : Finset ℝ) :
    (zeros p S).card ≤ degree p*S.card^2 := by
  classical
  by_cases empty : S=∅
  · subst S
    have h : zeros p ∅=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact Finset.notMem_empty _ ((Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1) 0)
    simp [h]
  let Q := p.map (algebraMap ℚ ℝ)
  have n : Q≠0 := by
    exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective)).mpr hp
  have e : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  have h : ((zeros p S).card : ℚ≥0) / (S.card:ℚ≥0)^3 ≤ (degree p : ℚ≥0)/S.card := by
    have r : zeros p S = (Fintype.piFinset (fun _ : Fin 3=>S)).filter
        (fun x=>MvPolynomial.eval x Q=0) := by
      ext x
      unfold zeros cube
      rw [Finset.mem_filter,Finset.mem_filter,aeval_def,eval_map]
    rw [r]
    exact MvPolynomial.schwartz_zippel_totalDegree n S
  have pos : (0 : ℚ≥0)<S.card := by exact_mod_cast e
  have g := (div_le_iff₀ (pow_pos pos 3)).mp h
  rw [show (S.card:ℚ≥0)^3=(S.card:ℚ≥0)*(S.card:ℚ≥0)^2 by ring,← mul_assoc,
    div_mul_cancel₀ _ pos.ne'] at g
  exact_mod_cast g

end LineOpen
