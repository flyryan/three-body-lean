module

public import ThreeBody.SpatialRadialVerdict

/-! # Two collinear starts with opposite exact verdicts -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Enclosures.Twins

def first : Problem :=
  ⟨1,1,1,429/311,(![-1,0,0],![0,0,0],![1,0,0]),(0,0,0)⟩

def second : Problem :=
  ⟨1,1,1,429/311,(![3/7,0,0],![-8/7,0,0],![5/7,0,0]),
    (![-13/7,0,0],![2/7,0,0],![11/7,0,0])⟩

lemma validA : first.Valid := by decide +kernel
lemma validB : second.Valid := by decide +kernel

def SameData (d : Problem) (h : d.Valid) :=
  let p := d.parameters h
  p.size d.X = 2 ∧ p.relative d.X d.V = 0 ∧
    p.compareEnergy d.X d.V (2145/311) 0 = .eq

set_option maxHeartbeats 2000000 in
theorem sameA : SameData first validA ∧ first.boundTest validA = some true := by
  unfold SameData
  decide +kernel

set_option maxHeartbeats 2000000 in
theorem sameB : SameData second validB ∧ second.boundTest validB = some false := by
  unfold SameData
  decide +kernel

end Enclosures.Twins

end ThreeBody.Space
