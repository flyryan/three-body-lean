module

public import ThreeBody.SpaceFlyoutReduceBinder

/-! # Regrouping the final launch evaluator without losing any precision -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
def View (P Q : Series) : Prop := ∀ x : State, P.val x = Q.val x

lemma View.self (P : Series) : View P P := fun _ => rfl

lemma View.join {P Q U V : Series} (h : View P Q) (h' : View U V) :
    View (P+U) (Q+V) := by
  intro x
  rw [Series.add_val,Series.add_val,h x,h' x]

lemma View.shrink {P Q U : Series} (h : View P Q)
    (he : equal (Jet.pure (trim Q)) (Jet.pure U) = true) : View P U := by
  have hq : trim Q = U := congrArg Jet.series (exact_tile he)
  intro x
  rw [←hq,trim_eq,Series.trim_val,h x]

lemma View.cluster {p q : Parcel} {U V : Series}
    (h : View p.dense U) (h' : View q.dense V) : View (link p q).dense (U+V) :=
  h.join h'

theorem quoted {C : Config} {P Q : Series} {d : ℚ}
    (h : Priced C ⟨P,d⟩) (hh : View P Q) : Priced C ⟨Q,d⟩ := by
  intro p k hp hs hk
  have ht := h hp hs hk
  simp only [Shift.delta] at ht ⊢
  rw [hh] at ht
  exact ht

end Tidal.Shooting.Reduce

end ThreeBody.Space
