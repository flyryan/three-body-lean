import RatioLaunchSides

/-! Detection on one ordinary motion from one state. -/
namespace Three.RatioLaunch
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler RatioEuler
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot}


lemma carry (c : m.CartesianMotion I p v) (u : s∈I)
    (l : LineLaunch.test m (p s,v s)) (q : shape t a (p s,v s)) :
    ∀ t'∈I,shape t a (p t',v t') := by
  obtain ⟨_,g⟩:=(LineLaunch.on_motion c u).mp l
  exact fun _ j=>constant (Trace.valid c _ (holds u)) (g _ (holds u)) (g _ (holds j)) q

theorem plane (c : m.CartesianMotion I p v) (u : s∈I)
    (b : n≠0) (z : RealPhase.Data.Frame.inPlane n (p s,v s)) (ha : 0<a) (e : a≠1) :
    (∀ t'∈I,shape t a (p t',v t')) ↔
      shape t a (p s,v s) ∧ LineLaunch.test m (p s,v s) :=
  ⟨fun g=>⟨g s u,RatioEuler.plane c u b z ha e g⟩,fun ⟨d,l⟩=>carry c u l d⟩

theorem zero (c : m.CartesianMotion I p v) (u : s∈I)
    (k : m.angular (p s) (v s)=0) (ha : 0<a) (e : a≠1) :
    (∀ t'∈I,shape t a (p t',v t')) ↔
      shape t a (p s,v s) ∧ LineLaunch.test m (p s,v s) := by
  obtain ⟨_,d,z⟩:=Trace.state_plane (r:=(p s,v s)) (m:=m) (h:=m.energy (p s) (v s))
    ⟨Trace.valid c _ (holds u),rfl,k⟩
  exact plane c u d z ha e

end
end Three.RatioLaunch
