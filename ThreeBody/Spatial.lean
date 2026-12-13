module

public import ThreeBody.SpatialContactLaw

/-! # Maximal solutions of the spatial three-body problem through binary collisions -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

/-- A solution in physical time for all three bodies, including the
positions at binary collisions. The values of f outside D do not matter. -/
structure MaximalFlight (M : Masses) (Q V : Triple3) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  flight : Flight M (M.energyOf Q V) D f
  position : f 0 = Q
  velocity : HasDerivAt f V 0
  finite : LocallyFinite f D
  ends : Arrival f D (M.center Q) (M.center V)
  all : ∀ x y : E, M.angular Q V x y ≠ 0 → D = univ
  longest : ∀ e D' g, Flight M e D' g → g 0 = Q → HasDerivAt g V 0 →
    D' ⊆ D ∧ EqOn f g D'

theorem Start.maximal (H : Start M Q V z) (h : Sundman.ordinary Q) :
    MaximalFlight M Q V (lifetime M (M.energyOf Q V) z) (solution M Q V z) :=
  ⟨H.motion.flight _ _,H.initial,H.initial_rate h,H.motion.path_finite _ _,
    H.motion.arrival _ _,fun _ _ ha => H.forever ha,fun _ _ _ => H.longest h⟩

/-- Existence of one longest solution for arbitrary ordinary initial data.
The maximality clause compares with every admissible position curve. -/
theorem spatial (M : Masses) (Q V : Triple3) (h : Sundman.ordinary Q) :
    ∃ D f, MaximalFlight M Q V D f := by
  obtain ⟨z,H⟩ := start M Q V h
  exact ⟨_,_,H.maximal h⟩

theorem MaximalFlight.unique {D' : Set ℝ} (A : MaximalFlight M Q V D f)
    (B : MaximalFlight M Q V D' g) : D = D' ∧ EqOn f g D := by
  have h := A.longest _ _ _ B.flight B.position B.velocity
  have k := B.longest _ _ _ A.flight A.position A.velocity
  exact ⟨Subset.antisymm k.1 h.1,k.2.symm⟩

theorem zero_spin (A : MaximalFlight M Q V D f) (h : D ≠ univ) (x y : E) :
    M.angular Q V x y = 0 := by
  by_contra hn
  exact h (A.all x y hn)

end ThreeBody.Space
