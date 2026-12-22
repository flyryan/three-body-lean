import PhaseKineticMass

/-! Separate the angular and kinetic contributions of the two vectors. -/
namespace Three.PhaseKinetic
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {a b₀ : ℝ}


theorem spin (w : twin m t=Jacobi.opposite m (Axial.right t)) (a : m.Centered P)
    (U : Triple) (j : Bool) :
    m.angular P U=mu m t j • (axis t j P.pair ×₃ axis t j U.pair)+
      mu m t (!j) • (axis t (!j) P.pair ×₃ axis t (!j) U.pair) := by
  apply smul_right_injective (V ℝ) (total m).ne'
  dsimp only
  unfold Centered at a
  rw [smul_add,smul_smul,smul_smul,cancel,cancel]
  have y:=Axial.diagonal w P.pair U.pair
  rw [Axial.absolute,a,zero_cross,sub_zero,smul_smul] at y
  cases j
  · exact y
  exact y.trans (add_comm _ _)

theorem kinetic (w : twin m t=Jacobi.opposite m (Axial.right t))
    (a : m.Centered U) (j : Bool) :
    2*m.kinetic U=mu m t j*(axis t j U.pair ⋆₃ axis t j U.pair)+
      mu m t (!j)*(axis t (!j) U.pair ⋆₃ axis t (!j) U.pair) := by
  apply mul_left_cancel₀ (total m).ne'
  rw [mul_add,←mul_assoc _ (mu m t j) _,←mul_assoc _ (mu m t (!j)) _,cancel,cancel]
  have y:=SpinRates.metric (RingHom.id ℝ) w U.pair U.pair
  rw [Oval.ordinary m a] at y
  rw [mul_left_comm (2*m.mass) 2 _]
  cases j
  · exact y
  exact y.trans (add_comm _ _)

end
end Three.PhaseKinetic
