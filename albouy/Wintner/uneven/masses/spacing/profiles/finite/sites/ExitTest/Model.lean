module

public import ExitTest.Closure
public import ExitTest.Vanish

@[expose] public section
noncomputable section
namespace ExitTest

open Set Filter Topology

variable {σ : Type} {D : FieldLaw σ} {s p q : Poly σ}

/-- Along the actual trajectory the derivative is D/t. The trace records
the terms that survive when inverse time is set equal to zero. -/
structure Model (D : FieldLaw σ) (s : Poly σ) where
  eval : ℝ → Poly σ →+* ℝ
  clock : ∀ᶠ t in atTop, eval t s=t⁻¹
  diff : ∀ p, ∀ᶠ t in atTop,
    HasDerivAt (fun x => eval x p) (eval t (D p)/t) t
  trace : Poly σ →+* Polynomial ℝ
  vanish : ∀ p, Tendsto (fun t => eval t p) atTop (𝓝 0) ↔ trace p=0
  stable : ∀ p, trace p=0 → trace (D p)=0
  slow : ∀ p, Tendsto (fun t => eval t p / √t) atTop (𝓝 0)

namespace Model
variable (v : Model D s)

def read (p : Poly σ) : ℝ → ℝ := fun t => v.eval t p

lemma shift (i : ℕ) (p : Poly σ) :
    Shift i (v.read p) (v.read (step D i p)) := by
  filter_upwards [v.diff p] with t a
  simp only [read,step,map_sub,map_mul,map_natCast,sub_add_cancel]
  exact a

lemma stays (a : v.trace p=0) (i : ℕ) : v.trace (step D i p)=0 := by
  simp [step,v.stable p a,a]

lemma if_zero (a : ∀ᶠ t in atTop,v.eval t p=0) (i : ℕ) :
    ∀ᶠ t in atTop, v.eval t (step D i p)=0 := by
  obtain ⟨b,h⟩:=eventually_atTop.mp a
  filter_upwards [v.diff p,eventually_gt_atTop b,eventually_gt_atTop 0] with t d e w
  have u : HasDerivAt (fun _ : ℝ => (0:ℝ)) (v.eval t (D p)/t) t := by
    apply d.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds e] with x z
    exact (h x (le_of_lt z)).symm
  have c := (div_eq_zero_iff.mp (u.unique (hasDerivAt_const t 0))).resolve_right w.ne'
  simp [step,c,h t e.le]

lemma forward (l : Link D s p q) (a : ∀ᶠ t in atTop,v.eval t p=0) :
    ∀ᶠ t in atTop, v.eval t q=0 := by
  induction l with
  | stop e =>
    filter_upwards [v.clock,a,eventually_gt_atTop 0] with t c w pos
    rw [e,map_mul,c] at w
    exact (mul_eq_zero.mp w).resolve_left (inv_ne_zero pos.ne')
  | next i _ ih => exact ih (v.if_zero a i)

lemma backward (L : ListOfTests) (l : Link D s p q) (a : v.trace p=0)
    (b : L.Small (fun t => v.eval t q/t)) : L.Small (v.read p) := by
  induction l with
  | stop e =>
    intro ε u
    filter_upwards [v.clock,b ε u] with t c y C n k
    simpa only [read,e,map_mul,c,div_eq_inv_mul] using y C n k
  | next i _ ih =>
    exact ListOfTests.backward (ih (v.stays a i) b) (v.shift i _) ((v.vanish _).mpr a)

end Model

end ExitTest
