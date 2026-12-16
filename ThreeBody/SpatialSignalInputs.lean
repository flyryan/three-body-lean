module

public import ThreeBody.SpatialSignalClosure

/-! # Mass, distance and coordinate generators -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open scoped RealInnerProductSpace

lemma Poly.m₁ : Poly (fun z => z.M.m₁) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.m₂ : Poly (fun z => z.M.m₂) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.m₃ : Poly (fun z => z.M.m₃) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.grav : Poly (fun z => z.M.G) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.scale : Poly (fun z => z.M.total⁻¹) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.invAB : Poly (fun z => ‖ab z.Q‖⁻¹) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.invBC : Poly (fun z => ‖bc z.Q‖⁻¹) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Poly.invAC : Poly (fun z => ‖ac z.Q‖⁻¹) := by
  apply base
  simp only [generators,mem_union,mem_insert_iff,mem_singleton_iff]
  tauto

lemma Vec.qA : Vec (fun z => z.Q.1) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.qB : Vec (fun z => z.Q.2.1) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.qC : Vec (fun z => z.Q.2.2) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.vA : Vec (fun z => z.V.1) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.vB : Vec (fun z => z.V.2.1) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

lemma Vec.vC : Vec (fun z => z.V.2.2) := by
  apply coords
  intro y hy
  simp only [generators,mem_union]
  tauto

end ThreeBody.Space.Signal
