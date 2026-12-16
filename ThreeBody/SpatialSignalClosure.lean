module

public import ThreeBody.SpatialSignalFrame

/-! # Arithmetic and Euclidean operations inside the algebra -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open scoped RealInnerProductSpace
variable {s u : ScalarFn} {v w : VectorFn}

lemma Poly.const (c : ℝ) : Poly (fun _ => c) := ringOf.algebraMap_mem c

lemma Poly.add (hs : Poly s) (hu : Poly u) : Poly (fun z => s z + u z) :=
  ringOf.add_mem hs hu

lemma Poly.sub (hs : Poly s) (hu : Poly u) : Poly (fun z => s z - u z) :=
  ringOf.sub_mem hs hu

lemma Poly.neg (hs : Poly s) : Poly (fun z => -s z) :=
  ringOf.neg_mem hs

lemma Poly.mul (hs : Poly s) (hu : Poly u) : Poly (fun z => s z * u z) :=
  ringOf.mul_mem hs hu

lemma Poly.pow (hs : Poly s) (n : ℕ) : Poly (fun z => s z ^ n) :=
  ringOf.pow_mem hs n

lemma Vec.add (hv : Vec v) (hw : Vec w) : Vec (fun z => v z + w z) :=
  fun i => (hv i).add (hw i)

lemma Vec.sub (hv : Vec v) (hw : Vec w) : Vec (fun z => v z - w z) :=
  fun i => (hv i).sub (hw i)

lemma Vec.neg (hv : Vec v) : Vec (fun z => -v z) :=
  fun i => (hv i).neg

lemma Vec.scale (hs : Poly s) (hv : Vec v) : Vec (fun z => s z • v z) :=
  fun i => hs.mul (hv i)

lemma Vec.dot (hv : Vec v) (hw : Vec w) : Poly (fun z => ⟪v z,w z⟫) := by
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_three]
  exact (((hv 0).mul (hw 0)).add ((hv 1).mul (hw 1))).add ((hv 2).mul (hw 2))

lemma Vec.force (hv : Vec v) (hi : Poly (fun z => ‖v z‖⁻¹)) :
    Vec (fun z => pull (v z)) := by
  simpa only [pull,inv_pow] using Vec.scale (hi.pow 3) hv

end ThreeBody.Space.Signal
