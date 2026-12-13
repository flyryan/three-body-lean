module

public import ThreeBody.SpatialFullReturn

/-! # Validation of physical input supplied as fractions -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Enclosures
open ThreeBody.Release Arithmetic

def fromPoint (p : Search.Point) : Point :=
  ⟨known (p 0),known (p 1),known (p 2)⟩

def fromTrio (X : Search.Positions) : Trio :=
  (fromPoint X.1,fromPoint X.2.1,fromPoint X.2.2)

@[simp] lemma fromPoint_ok (p : Search.Point) : vec (fromPoint p) = Search.point p := by
  simp only [fromPoint,vec,Number.val_known]
  ext i
  fin_cases i <;> rfl

@[simp] lemma fromTrio_ok (X : Search.Positions) : points (fromTrio X) = Search.realize X := by
  simp only [points,fromTrio,fromPoint_ok,Search.realize]

lemma point_injective : Function.Injective Search.point := by
  intro x y h
  funext i
  have hi : (x i:ℝ) = y i := congrArg (fun p : E => p i) h
  exact_mod_cast hi

structure Problem where
  a : ℚ
  b : ℚ
  c : ℚ
  g : ℚ
  X : Search.Positions
  V : Search.Positions

namespace Problem
variable (d : Problem)

def Valid := 0 < d.a ∧ 0 < d.b ∧ 0 < d.c ∧ 0 < d.g ∧
  d.X.2.1 ≠ d.X.1 ∧ d.X.2.2 ≠ d.X.2.1 ∧ d.X.1 ≠ d.X.2.2

instance : Decidable d.Valid := by unfold Valid; infer_instance

def system (h : d.Valid) : System where
  a := known d.a
  b := known d.b
  c := known d.c
  g := known d.g
  ha := by rw [Number.val_known]; exact_mod_cast h.1
  hb := by rw [Number.val_known]; exact_mod_cast h.2.1
  hc := by rw [Number.val_known]; exact_mod_cast h.2.2.1
  hg := by rw [Number.val_known]; exact_mod_cast h.2.2.2.1

theorem ordinary (h : d.Valid) : Ordinary (fromTrio d.X) := by
  rw [Ordinary,fromTrio_ok,ordinary_edges]
  simp only [Search.realize,sub_ne_zero,Ne,point_injective.eq_iff]
  exact h.2.2.2.2

noncomputable def Flight (h : d.Valid) (D : Set ℝ) (f : ℝ → Triple3) :=
  MaximalFlight (d.system h).physical (Search.realize d.X) (Search.realize d.V) D f

theorem flight (h : d.Valid) : ∃ D f, d.Flight h D f := by
  apply spatial
  rw [← fromTrio_ok]
  exact d.ordinary h

theorem as_input (h : d.Valid) {D : Set ℝ} {f : ℝ → Triple3} (H : d.Flight h D f) :
    MaximalFlight (d.system h).physical (points (fromTrio d.X)) (points (fromTrio d.V)) D f := by
  rw [fromTrio_ok,fromTrio_ok]
  exact H

end Problem

end ThreeBody.Space.Enclosures
