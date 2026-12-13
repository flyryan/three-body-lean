module

public import ThreeBody.ExactCount

/-! # Concrete launch and count results by kernel reduction

The data and decisions use rational arithmetic throughout. The final
theorems concern the Newtonian motions in real coordinates.
-/
@[expose] public section
namespace ThreeBody.Exact.Examples
set_option maxRecDepth 8000
set_option maxHeartbeats 2400000

def uneven : Parameters :=
  ⟨17,26,41,1/378,by norm_num,by norm_num,by norm_num,by norm_num⟩

def triangle17 : Triple 2 := (![0,0],![1,0],![3/5,7/10])
def closing (s : ℚ) : Triple 2 :=
  (![0,0],![-7459/7500*s,-287/30000*s],![-2263/3750*s,-10409/15000*s])

theorem slow_answer :
    uneven.energy triangle17 (closing (1/2)) = .lt ∧
    uneven.classify triangle17 (closing (1/2)) = .noDirect .shapeSpeed ∧
    uneven.count triangle17 (closing (1/2)) = .two := by decide +kernel

/-- The submitted velocity fails even though two other velocities have
the same energy and the same center velocity and do work. -/
theorem two_others :
    ¬uneven.Direct triangle17 (closing (1/2)) ∧
    ∀ b, ∃ V W, V ≠ W ∧ uneven.launches triangle17 b
      (uneven.real.energyOf (embed triangle17) (embed (closing (1/2)))) = {V,W} := by
  have h := uneven.correct triangle17 (closing (1/2))
  rw [slow_answer.2.1] at h
  refine ⟨h,fun b => ?_⟩
  have hh := uneven.count_correct triangle17 (closing (1/2)) 0 b
  rw [slow_answer.2.2,Parameters.level,Rat.cast_zero,add_zero] at hh
  exact hh

theorem count_table :
    uneven.countAt triangle17 (-27/4) = .zero ∧
    uneven.countAt triangle17 (-20/3) = .undecided ∧
    uneven.countAt triangle17 (-19/3) = .atLeastTwo ∧
    uneven.countAt triangle17 (-35/8) = .two ∧
    uneven.countAt triangle17 0 = .one := by decide +kernel

theorem open_input :
    uneven.energy triangle17 (closing 1) = .gt ∧
    uneven.classify triangle17 (closing 1) = .undecided ∧
    uneven.count triangle17 (closing 1) = .one := by decide +kernel

def asymmetric : Parameters := ⟨1,2,5,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def equal3 : Triple 3 := (![0,0,0],![1,1,0],![1,0,1])
def scaling3 (s : ℚ) : Triple 3 := (![0,0,0],![s,s,0],![s,0,s])

/-- Two directions work at negative energy, one at positive energy. -/
theorem spatial :
    asymmetric.energy equal3 (scaling3 2) = .lt ∧
    asymmetric.classify equal3 (scaling3 2) = .direct ∧
    asymmetric.classify equal3 (scaling3 (-2)) = .direct ∧
    asymmetric.energy equal3 (scaling3 3) = .gt ∧
    asymmetric.classify equal3 (scaling3 3) = .noCollision .equilateral ∧
    asymmetric.classify equal3 (scaling3 (-3)) = .direct := by decide +kernel

/-- A rational unit equilateral triangle in four ambient coordinates
lets us check exactly zero energy without rounding any coordinates. -/
def unit4 : Triple 4 := (![0,0,0,0],![1,0,0,0],![1/2,1/2,1/2,1/2])
def scaling4 (s : ℚ) : Triple 4 := (![0,0,0,0],![s,0,0,0],![s/2,s/2,s/2,s/2])

theorem escape_boundary :
    asymmetric.energy unit4 (scaling4 4) = .eq ∧
    asymmetric.classify unit4 (scaling4 4) = .noCollision .equilateral ∧
    asymmetric.classify unit4 (scaling4 (-4)) = .direct ∧
    asymmetric.countAt unit4 (-18) = .zero ∧ asymmetric.countAt unit4 (-17) = .one ∧
    asymmetric.countAt unit4 (-16) = .two ∧ asymmetric.countAt unit4 0 = .one := by
  decide +kernel

/-- A 3-4-5 triangle exactly on the inward-speed threshold.
The energy is strictly positive and angular momentum vanishes. -/
def boundary : Parameters :=
  ⟨1,9,7,60795/316,by norm_num,by norm_num,by norm_num,by norm_num⟩
def right : Triple 2 := (![0,0],![3,0],![3,4])
def approach : Triple 2 := (![0,0],![-30,7],![-30,-49])

def residual (p : Parameters) :=
  p.compareEnergy right approach (-(p.inward right approach)^2/p.size right) 2

theorem boundary_answer :
    boundary.energy right approach = .gt ∧ boundary.hasSpin right approach = false ∧
    0 < boundary.inward right approach ∧ residual boundary = .eq ∧
    boundary.classify right approach = .noCollision .inwardSpeed := by decide +kernel

theorem boundary_impossible : ¬boundary.TotalCollision right approach := by
  have h := boundary.correct right approach
  rw [boundary_answer.2.2.2.2] at h
  exact h

/-- The three gravity values round to the same binary64 value. -/
def plus : Parameters := {boundary with g := 60795/316+1/10^36, hg := by norm_num}
def minus : Parameters := {boundary with g := 60795/316-1/10^36, hg := by norm_num}

theorem near_boundary :
    residual minus = .gt ∧ residual boundary = .eq ∧ residual plus = .lt := by
  decide +kernel

def equalMass : Parameters := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def shear : Triple 4 := (![0,0,0,0],![1,0,0,0],![1/2,0,0,0])

theorem other_branches :
    uneven.classify (0 : Triple 2) 0 = .outsideDomain ∧
    uneven.countAt (0 : Triple 2) 0 = .outsideDomain ∧
    uneven.classify triangle17 0 = .noDirect .shapeDirection ∧
    uneven.classify triangle17 (![0,0],![0,1],![0,0]) = .noCollision .spin ∧
    uneven.classify triangle17 triangle17 = .noCollision .outward ∧
    equalMass.classify unit4 shear = .noDirect .nonradial := by decide +kernel

/-- The classifier leaves the velocity undecided while the count gives a
singleton at exactly its energy. This is a concrete gap between the tasks. -/
theorem one_remains :
    uneven.Remains triangle17 (closing 1) ∧
    ∀ b, ∃ V, uneven.launches triangle17 b
      (uneven.real.energyOf (embed triangle17) (embed (closing 1))) = {V} := by
  refine ⟨(uneven.undecided_iff _ _).mp open_input.2.1,fun b => ?_⟩
  have hh := uneven.count_correct triangle17 (closing 1) 0 b
  rw [open_input.2.2,Parameters.level,Rat.cast_zero,add_zero] at hh
  exact hh

end ThreeBody.Exact.Examples
