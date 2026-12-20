import PoleFlatAxes

/-! Six coordinates for a planar outgoing state. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase.Data
variable {p : Site} {z : State} {w : Space} {l x : V ℝ}
namespace Pair
variable (a : Pair l) (p : Site)


abbrev Six := Fin 6 → ℝ

def base (b : Six) : State :=
  (a.add (b 0) (b 1),a.add (b 2) (b 3),0)

def want (b : Six) := a.add (b 4) (b 5)

def spin (b : Six) := p.C (a.base b)

def decode (b : Six) : State :=
  ((a.base b).1,(a.base b).2.1,
    (a.spin p b ⋆₃ a.spin p b)⁻¹ • (a.want b ×₃ a.spin p b))

def code (z : State) : Six :=
  ![a.i ⋆₃ z.1,a.j ⋆₃ z.1,a.i ⋆₃ z.2.1,a.j ⋆₃ z.2.1,a.i ⋆₃ p.n z,a.j ⋆₃ p.n z]

theorem basic (b) : Plane l (a.base b) := ⟨a.flat _ _,a.flat _ _⟩

theorem plane (b) : Plane l (a.decode p b) := a.basic b

theorem axis (k : PlaneGap.compatible l p.L) (b) :
    a.spin p b ⋆₃ a.want b = 0 := by
  obtain ⟨t,w⟩ := Restriction.tilt_real k.1 ((a.basic b).outer k.2)
  rw [spin,w,mul_dot,want,a.flat,mul_zero]

theorem leg (k : PlaneGap.compatible l p.L) {b} (c : a.spin p b ≠ 0) :
    p.n (a.decode p b) = a.want b := by
  change a.spin p b ×₃ ((a.spin p b ⋆₃ a.spin p b)⁻¹ • (a.want b ×₃ a.spin p b)) = _
  rw [cross_scaled,double_cross,a.axis p k,zero_smul,sub_zero,
    smul_smul,inv_mul_cancel₀ (sq_positive c).ne',one_smul]

theorem reads (k : PlaneGap.compatible l p.L) {b} (c : a.spin p b ≠ 0) :
    a.code p (a.decode p b) = b := by
  rw [code,a.leg p k c]
  ext i
  fin_cases i <;> simp [decode,base,want,left,right]

end Pair

end
end Three.PoleFlat
