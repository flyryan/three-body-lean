module

public import ThreeBody.Assess
public import ThreeBody.SpeedInterval

/-! # Speed changes, wrong-way turns and a surviving test case -/
@[expose] public section
namespace ThreeBody.Exact
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem Parameters.zero_turn {n : ℕ} (p : Parameters) {Q V : Triple n}
    (h : forced p.b p.c (x Q) (y Q) (z Q) = true) (hd : direction Q V = 0)
    (s : ℝ) (b : Space n) (t : ℝ) :
    ¬Collapse p.real (embed Q) b t (s • embed V) := by
  rw [forced_iff,x_cast,y_cast,z_cast] at h
  intro H
  have hh := H.side_test h
  have hw : Axis.direction (embed Q) (embed V) = 0 := by rw [← direction_cast,hd,Rat.cast_zero]
  have hr : Axis.x (s • embed V) = s • Axis.x (embed V) := by
    simp [Axis.x,rightGap,smul_sub]
  unfold Axis.direction Axis.turn at hh hw
  rw [hr,real_inner_smul_left,real_inner_smul_left] at hh
  linarith only [hh,congrArg (s * ·) hw]

namespace Examples
theorem side_fixed :
    forced uneven.b uneven.c (x triangle17) (y triangle17) (z triangle17) = true ∧
    direction triangle17 (closing 1) = 0 := by decide +kernel

/-- Every real multiple, including zero, fails for the same reason. -/
theorem all_multipliers (s : ℝ) (b : Space 2) (t : ℝ) :
    ¬Collapse uneven.real (embed triangle17) b t (s • embed (closing 1)) :=
  uneven.zero_turn side_fixed.1 side_fixed.2 s b t

theorem three_speeds :
    uneven.assess triangle17 (closing (1/2)) = .noDirect .shapeSpeed ∧
    uneven.assess triangle17 (closing 1) = .noDirect .shapeSpeed ∧
    uneven.assess triangle17 (closing 2) = .noDirect .pairTurn := by decide +kernel

def unitMass : Parameters := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def legs : Triple 2 := (![0,0],![3,0],![0,4])
def wrong : Triple 2 := (![0,0],![0,-1/10],![3/40,-2/5])
def survives : Triple 2 := (![0,0],![0,1/10],![9/40,-2/5])

theorem wrong_way :
    unitMass.resolve legs wrong = .undecided ∧
    0 < direction (Relabel.flip (Relabel.cycle (Relabel.cycle legs)))
      (Relabel.flip (Relabel.cycle (Relabel.cycle wrong))) ∧
    unitMass.assess legs wrong = .noDirect .pairTurn := by decide +kernel

theorem wrong_impossible : ¬unitMass.Direct legs wrong := by
  have hh := unitMass.assess_correct legs wrong
  rw [wrong_way.2.2] at hh
  exact hh

theorem open_case :
    unitMass.assess legs survives = .undecided ∧
    unitMass.count legs survives = .atLeastTwo := by decide +kernel

end Examples
end ThreeBody.Exact
