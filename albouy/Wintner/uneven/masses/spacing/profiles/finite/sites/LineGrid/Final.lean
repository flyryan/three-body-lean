module

public import LineGrid.All
public import LineGrid.Box

@[expose] public section
namespace LineGrid
noncomputable section
open scoped Matrix Classical
open LineSite


open LineLanes

/-- One statement carries all three identities on the common grid and
the four corner tests over arbitrary extensions of the prime field. -/
theorem verified {K : Type} [Field K] [CharP K 31] :
    Certificate 8 p8 ∧ Certificate 9 p9 ∧ Certificate 10 p10 ∧
      ∀ x : ℕ→K, solves x cases31 → ∀ j∈keys31, x j=0 :=
  ⟨check8,check9,check10,fun _ h _ e=>vanish h e⟩

end

end LineGrid
