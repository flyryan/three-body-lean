import ExitNormalPlane

/-! Planarity at one relative state propagates in either time direction. -/
namespace Three.ExitNormal
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve RealPhase.Data RealPhase.Data.Restriction ExitMirror Set 
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {x : State} {r : Snapshot}


lemma valid (c : regular x) :
    m.Valid (m.body x.1,m.body x.2) := by
  refine ⟨?_,body_centered _ _,body_centered _ _⟩
  rw [←Triple.admissible,body_pair]
  exact c

lemma test (m₀ : Data) (j : n≠0) (c : regular x) :
    lies n x ↔ x∈Zeros (Frame.planeIdeal n) := by
  have a := (actual (r:=(m₀.body x.1,m₀.body x.2)) j).trans
    (Frame.plane_zero (valid (m:=m₀) c) n)
  simpa only [relative,body_pair] using a

theorem propagate (c : m.Motion I z) (i : s∈I) (k : t∈I) (j : n≠0)
    (e : lies n (z s)) : lies n (z t) := by
  exact (test m j (c.ok t k)).mpr (propagation (Frame.plane_stable m n)
    c i k ((test m j (c.ok s i)).mp e))

lemma unique (j : n≠0) (e : ExitMirror.turn n v=v)
    (f : ExitMirror.turn n b=b) :
    ExitMirror.turn (pole v) b=b := by
  by_cases w : pole v=0
  · apply edge_ext <;> rw [ExitMirror.edge,w,SpanSpace.normal_zero]
  obtain ⟨t,r⟩:=axis j e
  obtain ⟨x,y⟩:=(sides j).mp f
  apply (sides w).mpr
  rw [r,dot_mul,dot_mul,x,y,mul_zero]
  exact ⟨rfl,rfl⟩

end
end Three.ExitNormal
