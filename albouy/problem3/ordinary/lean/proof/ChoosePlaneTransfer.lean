import ChoosePlaneLift

/-! Transfer the all-degree arc theorem by reflecting the trajectory and its equations. -/
namespace Three.ChoosePlane
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace ZeroPlane MvPolynomial
variable {m : Data} {h : ℝ} {r t : Snapshot} {n e d : V ℝ} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


lemma reflect (d : V ℝ) (r : Snapshot) (f : CartesianRing) :
    eval (cartVars r) (transform d f) = eval (cartVars (SpanSpace.flip d r)) f :=
  DFunLike.congr_fun (read_back d r) f

lemma flipped (p : Physical m h n r) (b : e ≠ 0) (u : m.CartesianMotion I Q V₀)
    (z : s ∈ I) (y : (Q s,V₀ s) = SpanSpace.flip (axis n e) r) :
    cartEquations (Trace.arc I Q V₀) = cartEquations (Curve.flat m h e) := by
  let d := axis n e
  have k := forward p.1 b p.2.1
  have a : (Q s,V₀ s) ∈ Curve.flat m h e := y.symm ▸ k
  have w : (SpanSpace.swap d (Q s),SpanSpace.swap d (V₀ s)) = r :=
    (congrArg (SpanSpace.flip d) y).trans (Orient.undo_state d r)
  have j := (p.2.2.2.1 (Orient.motion d u) z w).2.2.1
  refine le_antisymm ?_ ?_
  · intro f x t i
    have v : transform d f ∈ cartEquations (Curve.flat m h n) := by
      rw [←j]
      rintro _ ⟨l,g,rfl⟩
      change eval (cartVars (SpanSpace.flip d (Q l,V₀ l))) (transform d f) = 0
      rw [reflect,Orient.undo_state]
      exact x _ (Trace.holds g)
    have q := v _ (reverse p.1 b i)
    rw [reflect,show SpanSpace.flip d (SpanSpace.flip (axis n e) t) = t from
      Orient.undo_state d t] at q
    exact q
  intro f x t i
  have l := Trace.contains_arc u z i
  exact x _ ⟨Trace.level a.1 l,Trace.keep_plane a.1.1 a.2 _ l⟩

theorem move (p : Physical m h n r) (b : e ≠ 0) :
    Physical m h e (SpanSpace.flip (axis n e) r) := by
  have k := forward p.1 b p.2.1
  obtain ⟨I,Q,V₀,j,x,y,u⟩ := m.local_existence k.1.1
  have w : (Q 0,V₀ 0) = SpanSpace.flip (axis n e) r := Prod.ext x y
  exact physical k.1 (height_of_motion u j w k.1 b (flipped p b u j w)) b k.2

end
end Three.ChoosePlane
