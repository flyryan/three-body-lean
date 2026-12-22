import RatioPlanePlane

/-! Zero angular momentum forces a common plane, even at a lineup. -/
namespace Three.RatioPlane
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ}


lemma zero_state (v : m.Valid r) (k : m.angular r.1 r.2=0) : RatioTrace.flat r := by
  obtain ⟨_,e,u⟩:=Trace.state_plane (r:=r) (m:=m) (h:=m.energy r.1 r.2) ⟨v,rfl,k⟩
  exact flat_state e u

theorem zero (c : m.CartesianMotion I p v) (u : s∈I)
    (k : m.angular (p s) (v s)=0)
    (ha : 0<a) (e : a≠1) (g : ∀ s'∈I,shape t a (p s',v s')) :
    ∀ s'∈I,area (p s',v s')=0 := by
  obtain ⟨_,d,z⟩:=Trace.state_plane (r:=(p s,v s)) (m:=m) (h:=m.energy (p s) (v s))
    ⟨Trace.valid c _ (holds u),rfl,k⟩
  exact plane c u d z ha e g

theorem preserved_zero (b : S⊆m.shell h 0) (q : (cartEquations S).IsPrime)
    (d : m.Persists S) (ha : 0<a) (n : a≠1) (g : ∀ r∈S,shape t a r) :
    Ruler.Straight S :=
  RatioTrace.preserved b q d ha n g (fun _ i=>zero_state (b i).1 (b i).2.2)

end
end Three.RatioPlane
