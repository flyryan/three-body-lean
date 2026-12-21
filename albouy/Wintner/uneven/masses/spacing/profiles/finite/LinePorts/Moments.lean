module

public import LinePorts.Weight

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


lemma Flat.observe {v : Cov} (h : Flat v) (m : Col) (k : All) (X : Col) :
    v (act m k X)=v (accel m k X) := by
  change v (accel m k X-(fun _=>accel m k X 0))=_
  rw [map_sub,h,sub_zero]

namespace Frame
variable (F : Frame)

lemma zeroth (m : Col) {v : Cov} (h : Flat v) :
    takeWith (F.weights m v) 1=v (gravity m F.X F.X) := by
  rw [gravity,h.observe,←show Strait.mean m F.X (fun _ _=>1)=accel m (baseEdges F.X) F.X by
    funext i; simp [Strait.mean,Strait.pull,baseEdges,accel]]
  exact F.aggregate m v (fun _ _=>1)

lemma first (m : Col) {v : Cov} (h : Flat v) (T : Col) :
    takeWith (F.weights m v) (edges (F.slope T))=v (gravity m F.X T) := by
  rw [F.aggregate,gravity,h.observe]
  congr 1
  funext i
  unfold Strait.mean accel
  refine Finset.sum_congr rfl fun j _=>?_
  by_cases b : i=j
  · simp [b,Strait.pull]
  have p := sub_ne_zero.mpr (F.inj.ne (Ne.symm b))
  unfold Strait.pull slope baseEdges
  field_simp

lemma second (m : Col) {v : Cov} (h : Flat v) (T R : Col) :
    takeWith (F.weights m v) (edges (F.slope T)*edges (F.slope R))=
      v (pair m F.X T R) := by
  rw [←show edges (fun i j=>F.slope T i j * F.slope R i j)=
    edges (F.slope T)*edges (F.slope R) from rfl,F.aggregate,pair,h.observe]
  congr 1
  funext i
  unfold Strait.mean accel
  refine Finset.sum_congr rfl fun j _=>?_
  by_cases b : i=j
  · simp [b,Strait.pull]
  have p := sub_ne_zero.mpr (F.inj.ne (Ne.symm b))
  unfold Strait.pull slope tilt baseEdges
  field_simp

end Frame

end

end LinePorts
