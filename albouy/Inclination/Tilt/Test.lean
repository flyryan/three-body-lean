module

public import Tilt.Geometric

/-! A finite necessary and sufficient criterion on ordinary initial data. -/
@[expose] public section
noncomputable section
namespace Tilt
open Set
open scoped Matrix Real

variable {M : System} {I : Set ℝ} {q v : ℝ → Q ℝ} {u θ : ℝ}

def Test (M : System) (x y : Q ℝ) (θ : ℝ) : Prop :=
  let L := M.angular x y
  (θ = 0 ∧ comp (M.centered x) L = 0 ∧ comp (M.centered y) L = 0) ∨
  (θ = π / 2 ∧ MirrorPair M L (M.centered x) (M.centered y))

theorem Physical.iff_test (p : Physical M I q v) (hu : u ∈ I)
    (hl : M.angular (q u) (v u) ≠ 0) (hn : plane (q u) ≠ 0) :
    (∀ t ∈ I, plane (q t) ≠ 0 → tilt (M.angular (q t) (v t)) (plane (q t)) = θ) ↔
      Test M (q u) (v u) θ := by
  constructor
  · intro f
    rcases p.angle hu hl hn f with ⟨e,a⟩|⟨e,i,j,b,n,m,d⟩
    · exact Or.inl ⟨e,a u hu⟩
    · exact Or.inr ⟨e,i,j,b,n,m,(d u hu).1,(d u hu).2.1⟩
  · intro h t ht nt
    rw [p.conserved hu ht]
    rcases h with ⟨rfl,a,c⟩|⟨rfl,i,j,b,n,m,a,c⟩
    · exact zero_tilt hl nt (p.flat hu a c t ht).1
    · exact (p.centered.propagate hu m a c t ht).1.right n

/-- A local choice fixes the angle whenever the triangle is defined. -/
theorem Physical.from_local (p : Physical M I q v) (hu : u ∈ I)
    (hl : M.angular (q u) (v u) ≠ 0) (hn : plane (q u) ≠ 0)
    {J : Set ℝ} (op : IsOpen J) (hj : u ∈ J) (cn : IsPreconnected J) (sub : J ⊆ I)
    (fixed : ∀ t ∈ J, plane (q t) ≠ 0 →
      tilt (M.angular (q t) (v t)) (plane (q t)) = θ) :
    ∀ t ∈ I, plane (q t) ≠ 0 → tilt (M.angular (q t) (v t)) (plane (q t)) = θ := by
  have g : Physical M J q v := ⟨op,cn,fun _ e => p.apart _ (sub e),
    fun _ e => p.first _ (sub e),fun _ e => p.second _ (sub e)⟩
  exact (p.iff_test hu hl hn).mpr ((g.iff_test hj hl hn).mp fixed)

end Tilt
