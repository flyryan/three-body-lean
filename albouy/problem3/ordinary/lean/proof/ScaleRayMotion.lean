import ScaleRayDegree
import EndShiftFinal

/-! Conditional extension to every ordinary arc including bound motions, for fixed rates. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
open MvPolynomial Sampled
namespace Path
variable {n : ℕ} {R : Path} {m : Data} {p : Snapshot} {c : Fin n → ℝ}
  {x : ℝ} {f : Sampled.Poly n}


def Observes (R : Path) (m : Data) (p : Snapshot) (c : Fin n → ℝ)
    (x : ℝ) (f : Sampled.Poly n) : Prop :=
  ∀ {I : Set ℝ} {q v : ℝ → Triple} {s t : ℝ}, m.CartesianMotion I q v →
    s ∈ I → (q s, v s) = R.launch p x → t ∈ times I s c →
    (∀ᶠ u in 𝓝 t, watch q v s c u f = 0) →
      Clocks.allValues (R.level p x m) f

theorem observes (k : holds m c f (R.launch p x) → Clocks.allValues (R.level p x m) f) :
    R.Observes m p c x f := by
  intro I q v s t a j e w g
  apply k
  rw [←e]
  exact from_germ a j w g

theorem of_family (h : m.Valid p) (a : 0 < x)
    (d : Patch.family (EndShift.reachable m (R.launch p x)))
    (b : ∀ i, 0 < c i) (o : StrictMono c) : R.Exact m p c x := by
  intro f j
  have k : R.launch p x ∈ R.level p x m := ⟨R.valid h a,rfl,rfl⟩
  exact Clocks.decouple (EndShift.level k) d (EndShift.sharing m _) b o
    (EndShift.here _ _) j

theorem finite_arcs (h : m.Valid p) (N : p.2.pair ≠ 0)
    (e : ∀ᶠ x in atTop, R.Exact m p c x) (k : ℕ) :
    {s : ℝ | 0 < s ∧ ∃ f : Sampled.Poly n, f.totalDegree ≤ k ∧
      ¬R.Observes m p c s f}.Finite := by
  apply (R.finite_degree m p c h N e k).subset
  rintro s ⟨a,f,b,d⟩
  by_contra y
  exact d (observes fun l => Classical.byContradiction fun q => y ⟨a,f,b,l,q⟩)

theorem all_arcs (h : m.Valid p) (N : p.2.pair ≠ 0)
    (e : ∀ᶠ x in atTop, R.Exact m p c x) :
    ∃ bad : Set ℝ, bad.Countable ∧ ∀ s : ℝ, 0 < s → s ∉ bad →
      ∀ f : Sampled.Poly n, R.Observes m p c s f := by
  refine ⟨_,R.countable m p c h N e,?_⟩
  intro s a d f
  have g : R.Exact m p c s := Classical.byContradiction fun y => d ⟨a,y⟩
  intro I q v i t a j e w u
  exact observes (g f) a j e w u

end Path

end
end Three.ScaleRay
