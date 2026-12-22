module

public import ThreeBody.SpatialLaunch

/-! # The unique maximal flight from each of the three types of binary collision -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

/-- The greatest interval and uniqueness on every smaller interval,
formulated entirely in physical positions. -/
structure Greatest (M : Masses) (e : ℝ) (Q : Triple3) (y v d : E)
    (edge third : Triple3 → E) (D : Set ℝ) (f : ℝ → Triple3) : Prop where
  flight : Flight M e D f
  data : Junction M f Q edge third y v d
  finite : LocallyFinite f D
  ends : Arrival f D (M.center Q) y
  unique : ∀ D' g, Flight M e D' g → Junction M g Q edge third y v d →
    D' ⊆ D ∧ EqOn f g D'

/-- Return to the inertial frame after solving the centered contact problem. -/
lemma Greatest.of_centered {edge third : Triple3 → E} {y v d : E}
    (he : ∀ a q, edge (shiftBy a q) = edge q)
    (hk : ∀ a q, third (shiftBy a q) = third q + a)
    (h : let C := fun z => Run M e z ∧ orbit M e z 0 = centered M Q ∧
           HasDerivAt (fun t => third (orbit M e z t)) (v-y) 0 ∧
           Tendsto (fun t => unitEdge (edge (orbit M e z t))) (𝓝[≠] 0) (𝓝 d)
         ∃ z, C z ∧ ∀ w, C w → Match M e z w) :
    ∃ D f, Greatest M e Q y v d edge third D f := by
  obtain ⟨z,⟨H,hp,hr,hh⟩,hu⟩ := h
  refine ⟨_,_,H.flight (M.center Q) y,H.launch hp hr hh he hk,
    H.path_finite _ _,H.arrival _ _,?_⟩
  intro D f A J
  obtain ⟨w,W⟩ := A.follows
  obtain ⟨ha',hp',hr',hh'⟩ := W.launch A J he hk
  have ht := hu w ⟨W.run,hp',hr',hh'⟩
  rw [ht.domain,ht.path_eq]
  exact ⟨W.lives,ha'⟩

theorem binary₁ (M : Masses) (e : ℝ) (Q : Triple3) (y v d : E)
    (ha : Q.1 = Q.2.1) (hb : Q.2.1 ≠ Q.2.2) (hd : ‖d‖ = 1) :
    ∃ D f, Greatest M e Q y v d (fun q => q.2.1 - q.1) (fun q => q.2.2) D f :=
  Greatest.of_centered (fun _ _ => add_sub_add_right_eq_sub _ _ _) (fun _ _ => rfl)
    (contact₁ M e Q (v-y) d ha hb hd)

theorem binary₂ (M : Masses) (e : ℝ) (Q : Triple3) (y v d : E)
    (ha : Q.2.1 = Q.2.2) (hb : Q.2.2 ≠ Q.1) (hd : ‖d‖ = 1) :
    ∃ D f, Greatest M e Q y v d (fun q => q.2.2 - q.2.1) (fun q => q.1) D f :=
  Greatest.of_centered (fun _ _ => add_sub_add_right_eq_sub _ _ _) (fun _ _ => rfl)
    (contact₂ M e Q (v-y) d ha hb hd)

theorem binary₃ (M : Masses) (e : ℝ) (Q : Triple3) (y v d : E)
    (ha : Q.2.2 = Q.1) (hb : Q.1 ≠ Q.2.1) (hd : ‖d‖ = 1) :
    ∃ D f, Greatest M e Q y v d (fun q => q.1 - q.2.2) (fun q => q.2.1) D f :=
  Greatest.of_centered (fun _ _ => add_sub_add_right_eq_sub _ _ _) (fun _ _ => rfl)
    (contact₃ M e Q (v-y) d ha hb hd)

end ThreeBody.Space
