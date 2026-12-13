module

public import ThreeBody.PassageBalls
public import ThreeBody.PassageWords

/-! # From the local passage hypotheses to complete matched records

The relation `arc` is the endpoint relation of the intended ordinary
passages, with their entire crossing lists. The proof has no hypothesis
of a closed orbit. A local realization in the common balls is required
for each allowed passage and each mixed choice of boundary data.
-/
@[expose] public section
noncomputable section
namespace ThreeBody.Matching
open ThreeBody.Crossings

variable {I A B α : Type*}

def state (s : I ≃ I) (z : I → A × B) (i : I) : A × B :=
  ((z i).1, (z (s.symm i)).2)

def Realizes (arc : A × B → A × B → List α → Prop)
    (R : Rule A B) (w : List α) :=
  ∀ x : A × B, arc (x.1,(R x).2) ((R x).1,x.2) w

theorem glue {s : I ≃ I} {R : I → Rule A B} {z : I → A × B}
    {arc : A × B → A × B → List α → Prop} {w : I → List α}
    (localData : ∀ i, Realizes arc (R i) (w i)) (h : Matches s R z) (i : I) :
    arc (state s z i) (state s z (s i)) (w i) := by
  have q := localData i (z i)
  rw [h i] at q
  simpa only [state,s.symm_apply_apply] using q

variable [MetricSpace A] [MetricSpace B] {D : ℝ}
variable (d0 : 0 ≤ D) (size : ∀ x y : A × B, dist x y ≤ D)
variable {R : I → Rule A B} (h : ∀ i, Small (R i))
include d0 size h

omit h in
/-- A cyclic list of rules can be lifted to the integers. A period of
the chosen rules is automatically a period of the unique matched state. -/
theorem periodic {T : ℤ → Rule A B} {u : ℤ → A × B} {n : ℤ}
    (small : ∀ i, Small (T i))
    (hu : Matches (Equiv.addRight 1) T u)
    (per : ∀ i, T (i+n) = T i) : ∀ i, u (i+n) = u i := by
  let s : ℤ ≃ ℤ := Equiv.addRight 1
  let v := fun i => u (i+n)
  have hv : Matches s T v := by
    intro i
    change T i (u (i+n)) = ((u (i+1+n)).1,(u (i-1+n)).2)
    rw [← per i, show i+1+n=i+n+1 by omega, show i-1+n=i+n-1 by omega]
    exact hu (i+n)
  have hvu : v = u := (joint d0 size s small).unique
    ((fixed_iff _ _ _).mpr hv) ((fixed_iff _ _ _).mpr hu)
  exact fun i => congrFun hvu i

variable [CompleteSpace A] [CompleteSpace B] [Nonempty A] [Nonempty B]

/-- The same statement applies to an arbitrary cyclic permutation or
the two-sided shift. `walk` can contain repeated periods. -/
theorem realize (s : I ≃ I) (p : I → Passage α)
    (arc : A × B → A × B → List α → Prop)
    (one : ∀ i, Realizes arc (R i) (p i).raw) :
    ∃ u : I → A × B,
      (∀ i, arc (u i) (u (s i)) (p i).raw) ∧
      ∀ walk : List I, Erases ((walk.map p).flatMap Passage.raw)
        ((walk.map p).flatMap Passage.code) := by
  obtain ⟨z,hz,_⟩ := close d0 size s h
  exact ⟨state s z,glue one hz,fun walk => Passage.list (walk.map p)⟩

end ThreeBody.Matching
