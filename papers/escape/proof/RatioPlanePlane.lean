import RatioTraceFinal

/-! A common plane at just one time suffices. -/
namespace Three.RatioPlane
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ}


lemma flat_area (i : RealPhase.Data.Frame.inPlane (area r) r) : RatioTrace.flat r := by
  have x : B .x r.2.pair ⋆₃ area r=0 := i.2.2.1
  have y : B .y r.2.pair ⋆₃ area r=0 := i.2.2.2
  intro e
  rw [dot_comm]
  cases e
  · exact x
  · exact y
  · change (B .x r.2.pair+B .y r.2.pair) ⋆₃ area r=0
    rw [add_dot,x,y,add_zero]

lemma flat_state (b : n≠0) (z : RealPhase.Data.Frame.inPlane n r) :
    RatioTrace.flat r := flat_area (SpanSpace.normal b z)

lemma through (c : m.CartesianMotion I p v) (u : s∈I)
    (b : n≠0) (z : RealPhase.Data.Frame.inPlane n (p s,v s)) :
    ∀ s'∈I, RatioTrace.flat (p s',v s') :=
  fun _ j=>flat_state b (keep_plane (Trace.valid c _ (holds u)) z _ (contains_arc c u (holds j)))

theorem plane (c : m.CartesianMotion I p v) (u : s∈I)
    (b : n≠0) (z : RealPhase.Data.Frame.inPlane n (p s,v s))
    (ha : 0<a) (e : a≠1) (g : ∀ s'∈I, shape t a (p s',v s')) :
    ∀ s'∈I,area (p s',v s')=0 :=
  RatioTrace.ordinary c u ha e g (through c u b z)

end
end Three.RatioPlane
