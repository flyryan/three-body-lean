import IncidenceStraight

/-! Three potentially nonzero cross products suffice for a static state test. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


lemma Case.allowed (w : Case m h S) (j : r∈S) (i : Fin 4) (a : ℝ) :
    cone S (a • probe r i) := by
  intro F k
  have x : atArea F∈positionEquations S := k
  have c := SpanSpace.over_all w.shell w.prime w.tri w.all
    (fun _ y => Trace.state_plane (w.shell y)) j i a 0 0 1 _ x
  rw [blendPair,blend,blend,zero_smul,zero_smul,one_smul,add_zero,zero_add,eval_area,scaled_cross] at c
  exact c

theorem Case.criterion (w : Case m h S) (v : r∈m.shell h 0) :
    r∈S ↔ ∀ i, cone S (probe r i) := by
  refine ⟨fun j i => by simpa only [one_smul] using w.allowed j i 1,fun y => ?_⟩
  by_cases b : axial r
  · exact w.longitudinal v b
  unfold axial at b
  push Not at b
  obtain ⟨i,d⟩ := b
  exact w.contains d (y i) v (SpanSpace.axis (Trace.state_plane v) i)

theorem Case.decision (w : Case m h S) (v : r∈m.shell h 0) {i : Fin 4} (n : probe r i≠0) :
    r∈S ↔ cone S (probe r i) :=
  ⟨fun j => (w.criterion v).mp j i,
    fun b => w.contains n b v (SpanSpace.axis (Trace.state_plane v) i)⟩

end
end Three.Incidence
