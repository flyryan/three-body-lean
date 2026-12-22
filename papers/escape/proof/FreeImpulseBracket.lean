import FreeImpulseValue

/-! For the difference of the two infinitesimal translations only the mixed identity is needed. -/
namespace Three.FreeImpulse
noncomputable section
open RealPhase PathForce TailKernel TailChart LaunchChart MassForm FreeTangent ImpulseBridge Filter Topology
variable {m : Data} {σ s t : ℝ} {p z : State} {w : Point} {q v : V ℝ} {e : Edge}


def X (m : Data) (p : State) : State := (A m p.2,0)

def DX (m : Data) (p : State) (z : State) : State := (jac m p.2 z.2,0)

def bracket (m : Data) (p : State) : State :=
  DX m p (gap m p) - fderiv ℝ (gap m) p (X m p)

def column (m : Data) (s : ℝ) (p : State) : State :=
  kick m p.2 (-s) (bracket m (shiftBy m s p))

theorem formula (m : Data) (f : Clear p) (z : State) :
    omega m (bracket m p) z =
      pair m (fderiv ℝ (gap m) p z).2 (A m p.2) +
      pair m (gap m p).2 (jac m p.2 z.2) := by
  rw [bracket,←test_apply,map_sub,test_apply,test_apply,X,gap_mixed m f]
  simp only [omega,DX,MassForm.zero,sub_zero]
  rw [symmetric m f.1 (gap m p).2 z.2,swap m (gap m p).2]
  ring

theorem value_rate {h : ℝ → State} (m : Data) (f : Clear (h 0)) (d : HasDerivAt h z 0) :
    HasDerivAt (fun t => value m (h t)) (omega m (bracket m (h 0)) z) 0 := by
  rw [formula m f]
  have k := (gap_at m f).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
  exact MassForm.rate m (snd_rate k) (vary m (snd_rate d) f.1)

theorem curve {h : ℝ → State} (g : Eligible m (h 0)) (s : ℝ)
    (v : HasDerivAt h z 0) :
    HasDerivAt (fun t => impulse m s (h t)) (omega m (column m s (h 0)) z) 0 := by
  have n := FreeRank.speed_apart g
  have e : HasDerivAt (fun t => shiftBy m s (h t)) (kick m (h 0).2 s z) 0 :=
    shift_rate m v n s
  have u := value_rate (h:=fun t => shiftBy m s (h t)) (z:=kick m (h 0).2 s z)
    m (FreeRank.shifted g s) e
  rw [column,transport m n]
  exact u.congr_of_eventuallyEq
    ((v.continuousAt.eventually (eligible_near g)).mono fun _ a => (shifted a s).symm)

theorem row_rate (g : Eligible m p) (s : ℝ) (z : State) :
    HasDerivAt (fun t : ℝ => impulse m s (p+t • z)) (omega m (column m s p) z) 0 := by
  have a : Eligible m (p+(0:ℝ) • z) := by simpa using g
  have d := curve (h:=fun t => p+t • z) a s (travel p z)
  simpa only [zero_smul,add_zero] using d

end
end Three.FreeImpulse
