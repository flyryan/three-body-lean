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

theorem binary₁ (M : Masses) (e : ℝ) (Q : Triple3) (y v d : E)
    (ha : Q.1 = Q.2.1) (hb : Q.2.1 ≠ Q.2.2) (hd : ‖d‖ = 1) :
    ∃ D f, Greatest M e Q y v d (fun q => q.2.1 - q.1) (fun q => q.2.2) D f := by
  have he : ∀ a q, (shiftBy a q).2.1 - (shiftBy a q).1 = q.2.1 - q.1 :=
    fun _ _ => add_sub_add_right_eq_sub _ _ _
  have hk : ∀ a q, (shiftBy a q).2.2 = q.2.2 + a := fun _ _ => rfl
  obtain ⟨z,⟨H,hp,hr,hh⟩,hu⟩ := contact₁ M e Q (v-y) d ha hb hd
  refine ⟨_,_,H.flight (M.center Q) y,H.launch hp hr hh he hk,
    H.path_finite _ _,H.arrival _ _,?_⟩
  intro D f A J
  obtain ⟨w,W⟩ := A.follows
  obtain ⟨ha',hp',hr',hh'⟩ := W.launch A J he hk
  have ht := hu w ⟨W.run,hp',hr',hh'⟩
  rw [ht.domain,ht.path_eq]
  exact ⟨W.lives,ha'⟩

theorem binary₂ (M : Masses) (e : ℝ) (Q : Triple3) (y v d : E)
    (ha : Q.2.1 = Q.2.2) (hb : Q.2.2 ≠ Q.1) (hd : ‖d‖ = 1) :
    ∃ D f, Greatest M e Q y v d (fun q => q.2.2 - q.2.1) (fun q => q.1) D f := by
  have he : ∀ a q, (shiftBy a q).2.2 - (shiftBy a q).2.1 = q.2.2 - q.2.1 :=
    fun _ _ => add_sub_add_right_eq_sub _ _ _
  have hk : ∀ a q, (shiftBy a q).1 = q.1 + a := fun _ _ => rfl
  obtain ⟨z,⟨H,hp,hr,hh⟩,hu⟩ := contact₂ M e Q (v-y) d ha hb hd
  refine ⟨_,_,H.flight (M.center Q) y,H.launch hp hr hh he hk,
    H.path_finite _ _,H.arrival _ _,?_⟩
  intro D f A J
  obtain ⟨w,W⟩ := A.follows
  obtain ⟨ha',hp',hr',hh'⟩ := W.launch A J he hk
  have ht := hu w ⟨W.run,hp',hr',hh'⟩
  rw [ht.domain,ht.path_eq]
  exact ⟨W.lives,ha'⟩

theorem binary₃ (M : Masses) (e : ℝ) (Q : Triple3) (y v d : E)
    (ha : Q.2.2 = Q.1) (hb : Q.1 ≠ Q.2.1) (hd : ‖d‖ = 1) :
    ∃ D f, Greatest M e Q y v d (fun q => q.1 - q.2.2) (fun q => q.2.1) D f := by
  have he : ∀ a q, (shiftBy a q).1 - (shiftBy a q).2.2 = q.1 - q.2.2 :=
    fun _ _ => add_sub_add_right_eq_sub _ _ _
  have hk : ∀ a q, (shiftBy a q).2.1 = q.2.1 + a := fun _ _ => rfl
  obtain ⟨z,⟨H,hp,hr,hh⟩,hu⟩ := contact₃ M e Q (v-y) d ha hb hd
  refine ⟨_,_,H.flight (M.center Q) y,H.launch hp hr hh he hk,
    H.path_finite _ _,H.arrival _ _,?_⟩
  intro D f A J
  obtain ⟨w,W⟩ := A.follows
  obtain ⟨ha',hp',hr',hh'⟩ := W.launch A J he hk
  have ht := hu w ⟨W.run,hp',hr',hh'⟩
  rw [ht.domain,ht.path_eq]
  exact ⟨W.lives,ha'⟩

end ThreeBody.Space
