import ExitDirectionScale

/-! Cancel the physical acceleration in the primitive remainder. -/
namespace Three.ExitDirection
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve ExitColumn ExitKernel ExitAngle ExitImpulse
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}
  {X : ℝ → Point} {r a b u : ℝ}


def remainder (m : Data) (v : Point) (g t : ℝ) (Q P : Point) :=
  (P-v)-t • ExitImpulse.U m v g Q

theorem cancel (p : Scalene v) {P : ℝ→Point} (e : regular v (X s))
    (a : HasDerivAt X (P s) s)
    (b : HasDerivAt P ((g*t) • PathForce.A m (X s)) s) :
    HasDerivAt (fun z=>remainder m v g t (X z) (P z))
      (-(t • DU m v g (X s) (P s-v))) s := by
  have h:=(b.sub_const v).sub ((ExitImpulse.derivative p a e m g).const_smul t)
  rw [map_sub,force p,smul_sub,neg_sub,smul_smul,mul_comm t g]
  exact h

theorem physical (m : Data) (v q w : Point) (g : ℝ) (n : 0<t) :
    remainder m v g 1 (t⁻¹ • q) w=remainder m v g t q w := by
  rw [remainder,remainder,one_smul,scale m v q g (inv_pos.mpr n),inv_inv]

theorem regular_line (p : Scalene v) (m : Data) (n : δ≠0) (s : ℝ) :
    regular v (ExitLine.line s v (offset m v δ)) := by
  intro i
  rw [free_lift p]
  exact ExitLine.positive p m n i

end
end Three.ExitDirection
