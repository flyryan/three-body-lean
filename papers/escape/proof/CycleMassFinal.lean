import CycleMassMotion

/-! Preserving a marked plane, or the absence of any plane. -/
namespace Three.CycleMass
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


lemma plane (h : inPlane n r) : inPlane n (state r) := by
  refine ⟨h.2.1,?_,h.2.2.2,?_⟩
  · change (r.1.a-r.1.c) ⋆₃ n=0
    rw [show r.1.a-r.1.c=0-((r.1.b-r.1.a)+(r.1.c-r.1.b)) by abel,
      sub_dot,zero_dot,add_dot,h.1,h.2.1]
    norm_num
  change (r.2.a-r.2.c) ⋆₃ n=0
  rw [show r.2.a-r.2.c=0-((r.2.b-r.2.a)+(r.2.c-r.2.b)) by abel,
    sub_dot,zero_dot,add_dot,h.2.2.1,h.2.2.2]
  norm_num

lemma geometry (h : Geometry n r) : Geometry n (state r) := by
  unfold Geometry at h ⊢
  by_cases e : n=0
  · rw [ite_eq_left e] at h ⊢
    exact fun k d y=>h k d (plane (plane y))
  rw [ite_eq_right e] at h ⊢
  exact plane h

lemma inside (h : r∈slice m E ℓ n) : state r∈slice (data m) E ℓ n :=
  ⟨level h.1,plane h.2⟩

end
end Three.CycleMass
