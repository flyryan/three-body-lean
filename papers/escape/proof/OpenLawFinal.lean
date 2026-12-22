import OpenLawSlice

/-! Recover all phase equations, the Cartesian ideal and its height. -/
namespace Three.OpenLaw
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot}


theorem detects (c : m.CartesianMotion I p w) (i : s∈I)
    (k : (p s,w s)∈m.shell E ℓ) (a : Trace.hull m (p s,w s) = S)
    {d : ℕ} (h : (cartEquations S).height = d) :
    ExitLaw.detects (m:=m) (I:=I) (p:=p) (u₁:=w) (p s,w s) S d := by
  have e := (Trace.same_equations c i).1
  rw [a] at e
  refine ⟨a,?_,e,by rw [e,h]⟩
  rw [Trace.exact_ideal c i,←Trace.equations k.1,a]

theorem classify (c : m.CartesianMotion I p w) (i : s∈I)
    (k : (p s,w s)∈m.shell E ℓ) (f : exactOn m (p s,w s) E ℓ) :
    (ℓ≠0 ∧ (∀ t∈I,outside (p t,w t)) ∧
      ExitLaw.detects (m:=m) (I:=I) (p:=p) (u₁:=w) (p s,w s) (m.shell E ℓ) 4) ∨
    (∃ n : V ℝ,n≠0 ∧ (∀ t∈I,inPlane n (p t,w t)) ∧
      ExitLaw.detects (m:=m) (I:=I) (p:=p) (u₁:=w) (p s,w s) (slice m E ℓ n) 6) := by
  by_cases r : outside (p s,w s)
  · exact Or.inl ⟨ExitSpatial.spin k r,fun _ t=>stays c i t r,
      detects c i k (full k f r) (m.shell_real E ℓ).2.2.2.2⟩
  unfold outside at r
  push Not at r
  obtain ⟨n,z,y⟩:=r
  have q : (p s,w s)∈slice m E ℓ n := ⟨k,y⟩
  exact Or.inr ⟨n,z,fun _ t=>Trace.keep_plane k.1 y _ (Trace.contains_arc c i (Trace.holds t)),
    detects c i k (within k f z y) (PlaneGap.properties m E (compatible.of_point z q)).2.2.2.1⟩

end
end Three.OpenLaw
