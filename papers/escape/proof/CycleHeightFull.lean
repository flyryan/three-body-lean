import CycleShapeFinal

/-! A complete slice fixes the height difference for any enclosing prime family. -/
namespace Three.CycleHeight
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid CycleTips
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


theorem full (k : S ⊆ m.shell E ℓ) (h : (cartEquations S).IsPrime)
    (o : m.Persists S) (e : m.algebraicOnEnergy E S) (u : r∈S)
    (f : exactOn m r E ℓ) :
    (cartEquations S).height=(positionEquations S).height+4 := by
  have z := Trace.smallest k e o u
  apply (PlanarRates.equivalent k h o e).mpr
  by_cases a : outside r
  · have d : ℓ≠0 := by
      rintro rfl
      obtain ⟨n,y,v⟩:=Trace.state_plane (k u)
      exact a n y v
    rw [OpenLaw.full (k u) f a] at z
    exact ⟨ℓ,⟨d,cross_self _⟩,fun _ j=>z j.1⟩
  unfold outside at a
  push Not at a
  obtain ⟨n,d,v⟩:=a
  have g := compatible.of_point (ℓ:=ℓ) (m:=m) (h:=E) (r:=r) d ⟨k u,v⟩
  rw [OpenLaw.within (k u) f d v] at z
  exact ⟨n,g,z⟩

lemma four (k : r∈m.shell E ℓ) (f : exactOn m r E ℓ) :
    (cartEquations (Trace.hull m r)).height=(positionEquations (Trace.hull m r)).height+4 :=
  full (Trace.level k) (Trace.cart_prime k) (Trace.persistent m _) (Trace.closed k)
    (Trace.seed k.1) f

lemma exclusive (k : S ⊆ m.shell E ℓ) (h : (cartEquations S).IsPrime)
    (a : (cartEquations S).height=(positionEquations S).height+4)
    (c : (cartEquations S).height=(positionEquations S).height+5) : False := by
  have t := (ENat.add_le_add_iff_left (Ideal.height_ne_top (Tilt.pos_prime k h).ne_top)).mp
    (c.ge.trans a.le)
  norm_num at t

end
end Three.CycleHeight
