import ExitDetectFinal

/-! Evaluation of the readings and all polynomial tests on a late interval. -/
namespace Three.ExitAlong
noncomputable section
open Filter Topology ExitAlphabet ExitGerm ExitFour ExitPrimitive ExitLift
variable {ι : Type} [Fintype ι] {p : ι → Expr} {l : Edge}
  {r : ℝ → Edge → ℝ} {z : ℝ → ι → ℝ} {a b : Edge → ℝ}


abbrev idR := RingHom.id ℝ

def vector (z : ℝ → ι → ℝ) (i : ι) := put (fun s=>z s i)

lemma data (r : ℝ → Edge → ℝ) (a : Edge → ℝ) (l : Slot) :
    input k time (ExitRead.image r) a l = put (fun s=>input idR s (r s) a l) := by
  rcases l with ⟨j,t⟩
  fin_cases t <;> simp only [input,div_eq_mul_inv,pow_succ,pow_zero] <;> rfl

lemma reading (r : ℝ → Edge → ℝ) (a : Edge → ℝ) (p : Expr) :
    run k time (ExitRead.image r) a p = put (fun s=>run idR s (r s) a p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [run_C];rfl
  | add p q h i => simp only [map_add,h,i];rfl
  | mul_X p i h => simp only [map_mul,run_X,data,h];rfl

omit [Fintype ι] in
lemma test (z : ℝ → ι → ℝ) (p : Tests ι) :
    read k time (vector z) p = put (fun s=>read idR s (z s) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [ExitPrimitive.constant];rfl
  | add p q h i => simp only [map_add,h,i];rfl
  | mul_X p i h =>
    cases i with
    | none => simp only [map_mul,date,h];rfl
    | some j => simp only [map_mul,coord,h];rfl

end
end Three.ExitAlong
