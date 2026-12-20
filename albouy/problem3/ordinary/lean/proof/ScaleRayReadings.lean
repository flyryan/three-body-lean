import ScaleRaySymbols
import ScaleRayMatching

/-! Recovering the exact observation coordinates along the parameter family. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open Sampled MvPolynomial
namespace Path
variable {ι : Type} {n : ℕ} (R : Path) (p : Snapshot) (s t : ℝ) (w : Fin n → Snapshot)


def atLaunch (x : ℝ) (j : Sampled.Var n) : ℝ :=
  j.elim 0 (fun i => raw p.1 p.2 (R.d x) (R.v x) 0 i.2)

theorem opening (h : p.1.apart) (P : Sampled.Poly n) :
    Regular (fun x => point 0 (n:=n) (fun _ => R.launch p x) P) := by
  have u (j : Sampled.Var n) :
      Formula (fun x _ (_ : Unit → ℝ) => R.atLaunch p x j) := by
    rcases j with _|⟨i,z⟩
    · exact .const _
    exact raw_formula p.1 p.2 (.left R.r) (.left (R.r.inv R.hd))
      (.left R.s) (.const 0) z
  have e := Formula.eval (u:=fun x _ (_ : Unit → ℝ) => R.atLaunch p x) u P
  apply ((e.fixed 0).1 1 one_pos).congr
  intro x a
  have k : R.atLaunch p (n:=n) x = mark 0 (fun (_ : Fin n) => R.launch p x) := by
    funext j
    rcases j with _|⟨i,z⟩
    · rfl
    have l := read_raw p.1 p.2 (R.d x) (R.v x) 0 h (R.hd x a) z
    rw [radial_zero] at l
    exact l.symm
  exact congrArg (fun f => eval f P) k

def inputs (x y : ℝ) (z : Fin n → ℝ) (j : Sampled.Var n) : ℝ :=
  j.elim t (fun i => raw (w i.1).1 (R.marked s (w i.1))
    (R.d x*y) (R.v x/y) (z i.1) i.2)

theorem read (P : Sampled.Poly n) :
    Formula (fun x y z => eval (R.inputs s t w x y z) P) := by
  apply Formula.eval
  rintro (_|⟨i,j⟩)
  · exact .const _
  have d : Coeff (fun x y => R.d x*y) := (Coeff.left R.r).mul (.right .param)
  have d' : Coeff (fun x y => (R.d x*y)⁻¹) := by
    simp only [mul_inv]
    exact (Coeff.left (R.r.inv R.hd)).mul (.right .reciprocal)
  have v : Coeff (fun x y => R.v x/y) := by
    simp only [div_eq_mul_inv]
    exact (Coeff.left R.s).mul (.right .reciprocal)
  exact raw_formula _ _ d d' v (Formula.slot i) j

theorem inputs_eq (h : ∀ i, (w i).1.apart) {x y : ℝ} (a : 0 < x) (b : 0 < y)
    (z : Fin n → ℝ) :
    R.inputs s t w x y z = mark t (fun i => R.atScale x s (w i) y (z i)) := by
  funext j
  rcases j with _|⟨i,l⟩
  · rfl
  exact (read_raw (w i).1 (R.marked s (w i)) (R.d x*y) (R.v x/y) (z i)
    (h i) (mul_pos (R.hd x a) b) l).symm

end Path

end
end Three.ScaleRay
