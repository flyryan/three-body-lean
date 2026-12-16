module

public import ThreeBody.SpatialSignalDifferentiate

/-! # The ordinary Newtonian equations preserve the algebra -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open scoped RealInnerProductSpace
variable {s u : ScalarFn} {v w : VectorFn}
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

lemma inverseAB : Closed (fun z => ‖ab z.Q‖⁻¹) := by
  refine ⟨_,(positions_ab.dot (Vec.vB.sub Vec.vA)).neg.mul (Poly.invAB.pow 3),?_⟩
  intro M f e t H ho
  obtain ⟨ha,hb,_⟩ := by_body (H.regular ho).2.1.hasDerivAt
  exact inverse_rate (hb.sub ha) ((ordinary_edges _).mp ho).1

lemma inverseBC : Closed (fun z => ‖bc z.Q‖⁻¹) := by
  refine ⟨_,(positions_bc.dot (Vec.vC.sub Vec.vB)).neg.mul (Poly.invBC.pow 3),?_⟩
  intro M f e t H ho
  obtain ⟨_,hb,hc⟩ := by_body (H.regular ho).2.1.hasDerivAt
  exact inverse_rate (hc.sub hb) ((ordinary_edges _).mp ho).2.1

lemma inverseAC : Closed (fun z => ‖ac z.Q‖⁻¹) := by
  refine ⟨_,(positions_ac.dot (Vec.vC.sub Vec.vA)).neg.mul (Poly.invAC.pow 3),?_⟩
  intro M f e t H ho
  obtain ⟨ha,_,hc⟩ := by_body (H.regular ho).2.1.hasDerivAt
  apply inverse_rate (hc.sub ha)
  exact sub_ne_zero.mpr (sub_ne_zero.mp ((ordinary_edges _).mp ho).2.2).symm

lemma generator_rate (u : ScalarFn) (h : u ∈ generators) : Closed u := by
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff,
    components,mem_range,or_assoc] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩|
    ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact Closed.parameter (fun M => M.m₁)
  · exact Closed.parameter (fun M => M.m₂)
  · exact Closed.parameter (fun M => M.m₃)
  · exact Closed.parameter (fun M => M.G)
  · exact Closed.parameter (fun M => M.total⁻¹)
  · exact inverseAB
  · exact inverseBC
  · exact inverseAC
  · exact ⟨_,Vec.vA i,fun {_ _ _ _} H ho =>
      projected (by_body (H.regular ho).2.1.hasDerivAt).1 i⟩
  · exact ⟨_,Vec.vB i,fun {_ _ _ _} H ho =>
      projected (by_body (H.regular ho).2.1.hasDerivAt).2.1 i⟩
  · exact ⟨_,Vec.vC i,fun {_ _ _ _} H ho =>
      projected (by_body (H.regular ho).2.1.hasDerivAt).2.2 i⟩
  · exact ⟨_,forceA i,fun {_ _ _ _} H ho => projected (by_body (H.regular ho).2.2).1 i⟩
  · exact ⟨_,forceB i,fun {_ _ _ _} H ho => projected (by_body (H.regular ho).2.2).2.1 i⟩
  · exact ⟨_,forceC i,fun {_ _ _ _} H ho => projected (by_body (H.regular ho).2.2).2.2 i⟩

theorem Poly.closed (h : Poly s) : Closed s := closure generator_rate h

end ThreeBody.Space.Signal
