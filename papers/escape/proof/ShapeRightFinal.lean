import ShapeRightLine

/-! No fixed vertex can remain a right angle on any ordinary interval. -/
namespace Three.ShapeRight
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler Symmetry ShapeTime ShapeSingle
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot} {b f : ℝ}


theorem impossible (c : m.CartesianMotion I p v) (u : s∈I) (t : Edge) :
    ¬∀ t'∈I, relation t 1 1 (p t',v t') := by
  intro h
  obtain ⟨j,k⟩:=(ShapeSingle.ordinary c u one_pos one_pos).mp h
  rcases k with d|d
  · exact line (Trace.valid c _ (holds u)) d t j
  have e:=(IsoEqual.arc_iff c u).mpr d s u
  have q:=length_pos (Trace.valid c _ (holds u)) t
  change RealPhase.dist (p s).pair (Axial.left t)^2+1*RealPhase.dist (p s).pair (Axial.right t)^2=
    1*RealPhase.dist (p s).pair t^2 at j
  rw [e _ t,e (Axial.right t) t] at j
  apply pow_ne_zero 2 q.ne'
  linear_combination j

theorem launch (w : m.Valid r) (t : Edge) :
    ¬(relation t 1 1 r ∧ ShapeChoice.fixed m r) := by
  intro h
  obtain ⟨_,_,_,c,i,_,j⟩:=(ShapeSingle.launch w one_pos one_pos).mpr h
  exact impossible c i t j

theorem preserved (w : ∀ r∈S,m.Valid r) (d : m.Persists S)
    (g : ∀ r∈S,relation t 1 1 r) : S=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z i
  exact launch (w _ i) t ⟨g _ i,ShapeSingle.preserved w d one_pos one_pos g _ i⟩

end
end Three.ShapeRight
