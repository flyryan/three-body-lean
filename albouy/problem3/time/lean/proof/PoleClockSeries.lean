import ImplicitAnalyticFinal
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The germs used in an outer-distance expansion. -/
namespace Three.PoleClock
noncomputable section
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {O : Set E} {f g : ℝ × E → ℝ} {x : E}


/-- Analytic scalar square roots, by restriction from constant paths. -/
theorem root {u : E → ℝ} (a : AnalyticAt ℝ u x) (p : 0 < u x) :
    AnalyticAt ℝ (fun y => Real.sqrt (u y)) x := by
  let F := fun y => u y • (1 : C(Unit,ℝ))
  have h : AnalyticAt ℝ F x := a.smul analyticAt_const
  have v : ∀ i, 0 < F x i := by intro i; simpa [F] using p
  have d := ((ContinuousMap.evalCLM (M:=ℝ) ℝ ()).analyticAt _).comp
    ((ImplicitAnalytic.sqrt v).comp h)
  apply d.congr
  exact Eventually.of_forall fun y => by
    change Real.sqrt (F y ()) = _
    simp [F]

/-- Elementary expressions analytic at inverse distance zero throughout O.
No denominator including a square root is permitted to vanish there. -/
inductive Ready (O : Set E) : (ℝ × E → ℝ) → Prop
  | base {u : E → ℝ} (h : AnalyticOnNhd ℝ u O) : Ready O (fun z => u z.2)
  | par : Ready O Prod.fst
  | add {f g : ℝ × E → ℝ} (a : Ready O f) (b : Ready O g) : Ready O (fun z => f z + g z)
  | mul {f g : ℝ × E → ℝ} (a : Ready O f) (b : Ready O g) : Ready O (fun z => f z * g z)
  | inv {f : ℝ × E → ℝ} (a : Ready O f) (h : ∀ x ∈ O, f (0,x) ≠ 0) : Ready O (fun z => (f z)⁻¹)
  | sqrt {f : ℝ × E → ℝ} (a : Ready O f) (h : ∀ x ∈ O, 0 < f (0,x)) : Ready O (fun z => Real.sqrt (f z))

theorem Ready.const (r : ℝ) : Ready O (fun _ => r) := .base analyticOnNhd_const

theorem Ready.neg (a : Ready O f) : Ready O (fun z => -f z) := by
  simpa only [neg_one_mul] using (Ready.const (-1)).mul a

theorem Ready.sub (a : Ready O f) (b : Ready O g) : Ready O (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using a.add b.neg

theorem Ready.pow (a : Ready O f) (n : ℕ) : Ready O (fun z => f z ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul a

theorem Ready.div (a : Ready O f) (b : Ready O g) (h : ∀ x ∈ O, g (0,x) ≠ 0) :
    Ready O (fun z => f z / g z) := by
  simpa only [div_eq_mul_inv] using a.mul (b.inv h)

theorem Ready.analytic (h : Ready O f) (u : x ∈ O) : AnalyticAt ℝ f (0,x) := by
  induction h with
  | base h => exact (h _ u).comp analyticAt_snd
  | par => exact analyticAt_fst
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | inv _ h a => exact a.inv (h _ u)
  | sqrt _ h a => exact root a (h _ u)

def front (f : ℝ × E → ℝ) := fun x => f (0,x)

theorem front_at (a : AnalyticAt ℝ f (0,x)) : AnalyticAt ℝ (front f) x :=
  a.comp (analyticAt_const.prod analyticAt_id)

theorem Ready.front (a : Ready O f) : AnalyticOnNhd ℝ (PoleClock.front f) O :=
  fun _ h => front_at (a.analytic h)

end
end Three.PoleClock
