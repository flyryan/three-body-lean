import SpinEnergyData

/-! Solving the scalar problem of matching energy and the magnitude of angular momentum. -/
namespace Three.SpinEnergy
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField ScaleFamily ScaleScalar Filter Topology
variable {m : Data} {p : State} {q v : Point} {K : Subfield ℝ} {d h w x : ℝ} {r : Snapshot}


def fits (m : Data) (p : State) (h w : ℝ) :=
  0 < w ∧ 0 < J m p ∧
    -(ScaleFamily.potential m p)^2 * J m p ≤ 4*ScaleFamily.kinetic m p*(h*w)

def disc (m : Data) (p : State) (h w : ℝ) :=
  (ScaleFamily.potential m p)^2 + 4*ScaleFamily.kinetic m p*(h*w)/J m p

def root (m : Data) (p : State) (h w : ℝ) :=
  (Real.sqrt (disc m p h w) - ScaleFamily.potential m p)/2

def size (m : Data) (p : State) (h w : ℝ) :=
  w * ScaleFamily.kinetic m p / ((root m p h w+ScaleFamily.potential m p)*J m p)

theorem admissible (a : fits m p h w) : 0 ≤ disc m p h w := by
  have j := (le_div_iff₀ a.2.1).mpr a.2.2
  unfold disc
  linarith

theorem equation (a : fits m p h w) :
    root m p h w * ((root m p h w + ScaleFamily.potential m p) * J m p)
    = h * (w * ScaleFamily.kinetic m p) := by
  let R := Real.sqrt (disc m p h w)
  have j : R^2 * J m p = (ScaleFamily.potential m p)^2*J m p +
      4*ScaleFamily.kinetic m p*(h*w) := by
    rw [show R^2 = disc m p h w from Real.sq_sqrt (admissible a),
      disc,add_mul,div_mul_cancel₀ _ a.2.1.ne']
  unfold root
  dsimp [R] at j
  linarith

theorem positive (e : ImpulseBridge.Eligible m p) :
    0 < root m p h w + ScaleFamily.potential m p := by
  unfold root
  linarith [Real.sqrt_nonneg (disc m p h w),(ScaleFamily.positive e).2]

end
end Three.SpinEnergy
