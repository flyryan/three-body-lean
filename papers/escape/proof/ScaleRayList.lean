import ScaleRayFiber
import ScaleRayFinite

/-! Only finitely many exceptions for arbitrary real combinations in any finite list of clock observables. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled
namespace Path
variable {ι : Type} [Fintype ι] {n : ℕ}
 (R : Path) (m : Data) (p : Snapshot) (c : Fin n → ℝ)


def Exact (t : ℝ) : Prop :=
  ∀ f : Sampled.Poly n, holds m c f (R.launch p t) →
    Clocks.allValues (R.level p t m) f

def matrix (f : ι → Sampled.Poly n) (k : ℕ) (x : ℝ) (i : ι) :=
  point (n:=n) 0 (fun _ => R.launch p x) ((D m c)^[k] (f i))

def bad (f : ι → Sampled.Poly n) :=
  {s : ℝ | 0 < s ∧ ∃ u : ι → ℝ, holds m c (linear f u) (R.launch p s) ∧
    ¬Clocks.allValues (R.level p s m) (linear f u)}

theorem finite_list (h : m.Valid p) (N : p.2.pair ≠ 0)
    (e : ∀ᶠ x in atTop, R.Exact m p c x) (f : ι → Sampled.Poly n) :
    (R.bad m p c f).Finite := by
  have j (k i) : Regular (fun x => R.matrix m p c f k x i) :=
    R.opening p h.1 _
  apply (ScaleRay.finite j).subset
  rintro s ⟨hs,u,a,d⟩
  refine ⟨hs,fun l => d ?_⟩
  obtain ⟨b,g,v,k,mv,vs⟩ := l u ((holds_linear (R.valid h hs) c f u).mp a)
  have l : ∀ᶠ x in atTop, Clocks.allValues (R.level p x m) (linear f (v x)) := by
    filter_upwards [e,eventually_gt_atTop (0 : ℝ)] with x i j
    exact i _ ((holds_linear (R.valid h j) c f (v x)).mpr (mv x j))
  intro t w r
  have y := fiber N k l hs t w r
  rw [linear_eval,vs,dotProduct_smul,smul_eq_mul] at y
  rw [linear_eval]
  exact (mul_eq_zero.mp y).resolve_left g

end Path

end
end Three.ScaleRay
