module

public import StepTest.Lengths

@[expose] public section
namespace StepTest
open Set Filter Topology Horizon Tilt Four Compass Survey EqualStep
open scoped Matrix
variable {m : Label→ℝ} {u : Row Label ℝ} {I : Set ℝ} {G : ℝ}
  {q v : ℝ→Row Label ℝ} {σ : Equiv.Perm Label} {x : Input}


/-- The four names need not arrive in their order on the line. -/
def progression (x : Input) : Bool :=
  decide (∃ i j k l : Label, 0<x.data j i ∧ ∀ a b : Label,
    x.data (![i,j,k,l] a) (![i,j,k,l] b)=((a.val:ℚ)-b.val)^2 * x.data j i)

theorem progression_iff (b : edge u=x.squares) (a : Apart u) :
    progression x=true ↔ ∃ σ : Equiv.Perm Label, Spaced (u ∘ σ) := by
  rw [progression,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j,k,l,p⟩
    exact detected b ![i,j,k,l] p
  rintro ⟨σ,s⟩
  have r : 0<edge (u ∘ σ) 1 0:=dot_pos (sub_ne_zero.mpr
    (a (σ 1) (σ 0) (σ.injective.ne (by decide))))
  have z:= (matches_iff σ b).mpr ⟨r,spacing.mp s⟩
  have d : ![σ 0,σ 1,σ 2,σ 3]=⇑σ:=by ext i;fin_cases i <;> rfl
  refine ⟨σ 0,σ 1,σ 2,σ 3,?_⟩
  change Matches x ![σ 0,σ 1,σ 2,σ 3]
  rwa [d]

end StepTest
