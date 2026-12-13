module

public import ThreeBody.SpaceReadClock

/-! # Executable positions and velocities at an ordinary series argument -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

def gapVector (u : Spinor) := numbers.forward u u

lemma gapVector_ok (u : Spinor) : vec (gapVector u) = Q (four u) :=
  vec_eq (number_model.forward (relate4 _) (relate4 _))

def positionRow (sys : Enclosures.System) (a : Block Number) : Trio :=
  let y := gapVector a.1.1
  let z := opposite (gapVector a.1.2.2)
  let o := memo3 (sys.center (origin,y,z))
  (diff3 origin o,diff3 y o,diff3 z o)

theorem positionRow_ok (sys : Enclosures.System) (a : Block Number) :
    points (positionRow sys a) = pos sys.physical (phaseOf a) := by
  simp only [points,positionRow,memo3_eq,vec_diff3,Enclosures.System.center_ok,
    vec_origin,vec_opposite,gapVector_ok]
  rfl

def edgeMomentum (u w : Spinor) (h : 0 < (normSq u).val) : Enclosures.Point :=
  scaled (memo ((normSq u).recip h)) (numbers.halfMap u w)

lemma edgeMomentum_ok (u w : Spinor) (h : 0 < (normSq u).val) :
    vec (edgeMomentum u w h) = P (four u) (four w) := by
  rw [edgeMomentum,vec_scaled,memo_eq,Number.val_recip,val_normSq]
  rw [vec_eq (number_model.halfMap (relate4 u) (relate4 w))]
  rfl

def Nonzero (a : Block Number) :=
  0 < (normSq a.1.1).val ∧ 0 < (normSq a.1.2.1).val ∧ 0 < (normSq a.1.2.2).val

lemma nonzero_iff (a : Block Number) : Nonzero a ↔ 0 < vol (phaseOf a) := by
  simp only [Nonzero,val_normSq,vol_pos]
  rfl

def velocityRow (sys : Enclosures.System) (a : Block Number) (h : Nonzero a) : Trio :=
  let x := memo3 (edgeMomentum a.1.1 a.2.1 h.1)
  let y := memo3 (edgeMomentum a.1.2.1 a.2.2.1 h.2.1)
  let z := memo3 (edgeMomentum a.1.2.2 a.2.2.2 h.2.2)
  (scaled (sys.a.recip sys.ha) (diff3 z x),
   scaled (sys.b.recip sys.hb) (diff3 x y),
   scaled (sys.c.recip sys.hc) (diff3 y z))

theorem velocityRow_ok (sys : Enclosures.System) (a : Block Number) (h : Nonzero a) :
    points (velocityRow sys a h) = vel sys.physical (phaseOf a) := by
  simp only [points,velocityRow,memo3_eq,vec_scaled,Number.val_recip,vec_diff3,edgeMomentum_ok]
  rfl

/-- Time and positions are defined even if two of the three bodies coincide. -/
structure Observation where
  time : Number
  frame : Block Number
  x : Trio

def observe (sys : Enclosures.System) (a : Row Number) (h : 0 < a.2.2.val) : Observation :=
  let p := rawBlock a h
  ⟨clockValue a h,p,positionRow sys p⟩

def Observation.speeds (sys : Enclosures.System) (o : Observation) (h : Nonzero o.frame) : Trio :=
  velocityRow sys o.frame h

variable {sys : Enclosures.System} {a : Row Number} {h : 0 < a.2.2.val}

lemma observe_position (ha : RelRow Value a A) :
    points (observe sys a h).x = projected sys.physical A := by
  rw [observe,positionRow_ok,rawBlock_ok ha]
  rfl

lemma observe_speed (ha : RelRow Value a A) (hn : Nonzero (observe sys a h).frame) :
    points ((observe sys a h).speeds sys hn) = vel sys.physical (unpack A) := by
  rw [Observation.speeds,velocityRow_ok,observe,rawBlock_ok ha]

lemma observe_nonzero (ha : RelRow Value a A) :
    Nonzero (observe sys a h).frame ↔ 0 < vol (unpack A) := by
  rw [nonzero_iff,observe,rawBlock_ok ha]

end Reading

end ThreeBody.Space
