import OpenMismatchFinal

/-! A common condition yields the full shell or the physical plane slice. -/
namespace Three.OpenLaw
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot}


def exactOn (m : Data) (r : Snapshot) (E : ℝ) (ℓ : V ℝ) : Prop :=
  ∀ n : V ℝ, Geometry n r → slice m E ℓ n ⊆ Trace.hull m r

theorem unequal (c : m.CartesianMotion I p w) (i : s∈I)
    (j : ∀ᶠ t in atTop,t∈I) (a : Window b)
    (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b))
    (k : (p s,w s)∈m.shell E ℓ) (d : m.m₁ ≠ m.m₃) :
    exactOn m (p s,w s) E ℓ :=
  fun _ y => OpenTest.slice_inside (OpenMismatch.excludes d) c i j y a l k

theorem full (k : r∈m.shell E ℓ) (f : exactOn m r E ℓ) (y : outside r) :
    Trace.hull m r=m.shell E ℓ := by
  have z := f 0 (by rw [Geometry,ite_eq_left rfl];exact y)
  rw [RateDate.ambient] at z
  exact Subset.antisymm (Trace.level k) z

theorem within (k : r∈m.shell E ℓ) (f : exactOn m r E ℓ) (d : n≠0)
    (y : inPlane n r) : Trace.hull m r=slice m E ℓ n := by
  have z := f n (by rw [Geometry,ite_eq_right d];exact y)
  exact Subset.antisymm (fun _ t=>⟨Trace.level k t,Trace.keep_plane k.1 y _ t⟩) z

end
end Three.OpenLaw
