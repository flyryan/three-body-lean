import FreeImpulseMatch

/-! An exact geometric value for the scalar read from the first physical correction. -/
namespace Three.FreeImpulse
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm FreeTangent ImpulseBridge Filter Topology
variable {m : Data} {σ s t : ℝ} {p z : State} {w : Point} {q v : V ℝ} {e : Edge}


theorem minus_dot (x y : V ℝ) : (-x) ⋆₃ y= -(x ⋆₃ y) := by
  rw [←neg_one_smul ℝ x,mul_dot,neg_one_mul]

theorem exact_gap (m : Data) (f : Clear p) (w : Point) :
    pair m (gap m p).2 w =
      contraction m (fun e => impulseAt (edgeAt p.1 e) (edgeAt p.2 e)) w := by
  have d := difference_rate m f w
  have b := FreeTangent.constant (f:=both m p w - primitive m p w)
    (fun r => (d r).continuousAt) (fun r _ => d r)
  have endpt : both m p w (1/2)=pair m (gap m p).2 w :=
    (minus m (flux m 1 p (1/2)) (flux m (-1) p (1/2)) w).symm
  have start : both m p w 0 = 0 := by
    simp only [both,flux,momentum_zero,MassForm.zero,sub_zero]
  rw [Pi.sub_apply,Pi.sub_apply,endpt,start] at b
  simp only [primitive,contraction,chain_end,chain_start,zero_dot,minus_dot] at b
  unfold contraction
  linear_combination b

def value (m : Data) (p : State) := pair m (gap m p).2 (A m p.2)

theorem to_projected (m : Data) (p : State) (s : ℝ) (e : Edge) :
    factors m e * (impulseAt (edgeAt (shiftBy m s p).1 e) (edgeAt (shiftBy m s p).2 e)
      ⋆₃ edgeAt (A m p.2) e) = ImpulseBridge.projected (factors m) (A m) s e p := by
  simp only [ImpulseBridge.projected,ImpulseGeometry.weight,shiftBy,impulseAt,impact,mul_dot,
    div_eq_mul_inv,mul_inv]
  ring

theorem shifted (g : Eligible m p) (s : ℝ) :
    value m (shiftBy m s p) = impulse m s p := by
  unfold value
  rw [exact_gap m (FreeRank.shifted g s)]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) (to_projected m p s .x) (to_projected m p s .y))
    (to_projected m p s .z)

end
end Three.FreeImpulse
