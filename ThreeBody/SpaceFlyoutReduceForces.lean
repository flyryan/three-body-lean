module

public import ThreeBody.SpaceFlyoutReduceRoot

/-! # Structural evaluation of the perturbing force -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
def vel (C : Config) := Jet.scale (-1/2) (mul C Jet.i (Jet.left-Jet.right))

lemma vel_eq : vel = Jet.vel := by
  funext C
  unfold vel
  simp only [mul_eq]
  rfl

def radius (C : Config) := mul C Jet.pos.bar Jet.pos

lemma radius_eq : radius = Jet.radius := by
  funext C
  unfold radius
  simp only [mul_eq]
  rfl

def theta (C : Config) :=
  cut (Jet.spin - Jet.scale (3/2) (imagPart C (mul C Jet.pos.bar (vel C))))

lemma theta_eq : theta = Jet.theta := by
  funext C
  unfold theta
  simp only [cut_eq,imagPart_eq,mul_eq,vel_eq]
  rfl

def phase (C : Config) := mul C (mul C (radius C) (theta C)) (sqr C Jet.distance)

lemma phase_eq : phase = Jet.phase := by
  funext C
  unfold phase
  simp only [mul_eq,radius_eq,theta_eq,sqr_eq]
  rfl

def bundle (C : Config) (a d : Jet) : Exterior :=
  let dist2 := sqr C Jet.distance
  ⟨mul C dist2 (cut (a-d)),Jet.scale (-3/2) (mul C dist2 (realPart (a+d)))⟩

lemma bundle_eq : bundle = Exterior.bundle := by
  funext C a d
  unfold bundle
  simp only [sqr_eq,mul_eq,cut_eq,realPart_eq]
  rfl

def construct (C : Config) : Option Exterior := do
  let g := ratio C
  let a ← gravity C (Jet.rat 1 - g)
  let d ← gravity C (Jet.rat 1 + g)
  return bundle C a d

lemma construct_eq : construct = Exterior.construct := by
  funext C
  unfold construct
  simp only [ratio_eq,gravity_eq,bundle_eq]
  rfl

def work (C : Config) (g : Exterior) : Jet :=
  let uv := mul C Jet.pos (vel C)
  Jet.scale (1/2) (realPart (mul C uv.bar g.F))

lemma work_eq : work = Exterior.work := by
  funext C g
  unfold work
  simp only [mul_eq,vel_eq,realPart_eq]
  rfl

def torque (C : Config) (g : Exterior) : Jet :=
  let f := mul C (sqr C Jet.pos.bar) g.F
  mul C (radius C) (imagPart C f)

lemma torque_eq : torque = Exterior.torque := by
  funext C g
  unfold torque
  simp only [mul_eq,sqr_eq,radius_eq,imagPart_eq]
  rfl

def posRate (C : Config) (g : Exterior) : Jet :=
  let J := mul C Jet.i (phase C)
  cut (vel C - mul C (work C g) Jet.pos - Jet.scale (1/2) (mul C J Jet.pos))

lemma posRate_eq : posRate = Exterior.posRate := by
  funext C g
  unfold posRate
  simp only [mul_eq,phase_eq,cut_eq,vel_eq,work_eq]
  rfl

def velRate (C : Config) (g : Exterior) : Jet :=
  let a := mul C (radius C) Jet.pos.bar
  let J := mul C Jet.i (phase C)
  cut (-Jet.pos + Jet.scale (1/2) (mul C a g.F) - Jet.scale (1/2) (mul C J (vel C)))

lemma velRate_eq : velRate = Exterior.velRate := by
  funext C g
  unfold velRate
  simp only [mul_eq,radius_eq,phase_eq,cut_eq,vel_eq]
  rfl

def range (C : Config) : Jet := -(mul C (mul C (radius C) Jet.speed) Jet.distance)

lemma range_eq : range = Exterior.range := by
  funext C
  unfold range
  simp only [mul_eq,radius_eq]
  rfl

def pace (C : Config) (g : Exterior) : Jet :=
  let invS := Jet.ofMode {e := -1}
  let cube := mul C (sqr C Jet.distance) Jet.distance
  let a := mul C (sqr C (theta C)) cube
  mul C (mul C (radius C) invS) (cut (g.G+a))

lemma pace_eq : pace = Exterior.pace := by
  funext C g
  unfold pace
  simp only [mul_eq,sqr_eq,theta_eq,radius_eq,cut_eq]
  rfl

end Tidal.Shooting.Reduce

end ThreeBody.Space
