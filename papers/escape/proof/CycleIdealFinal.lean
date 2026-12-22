import CycleIdealReindex

/-! A full real slice after cycling yields a full real slice in the original order. -/
namespace Three.CycleIdeal
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid MvPolynomial CycleMass
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


variable (c : m.CartesianMotion I p w) (i : s∈I) (k : (p s,w s)∈m.shell E ℓ)
include c i k

theorem restore (h : r∈m.shell E ℓ)
    (q₀ : state r∈Trace.hull (data m) (state (p s,w s))) :
    r∈Trace.hull m (p s,w s) := by
  obtain ⟨a,f,e⟩ := Trace.closed k
  refine (e r h.1).mpr ⟨h.2.1,fun j=>?_⟩
  have g : f j∈cartEquations (Trace.hull m (p s,w s)) :=
    fun y hy=>((e y hy.1).mp hy).2 j
  rw [←undo]
  exact (on_arc c i g) _ q₀

theorem transfer (f : exactOn (data m) (state (p s,w s)) E ℓ) :
    exactOn m (p s,w s) E ℓ :=
  fun n h _ x=>restore c i k x.1 (f n (geometry h) (inside x))

end
end Three.CycleIdeal
