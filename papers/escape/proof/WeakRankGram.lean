import CombineShiftsFinal

/-! Use the measured coefficients as the times of the composed variations. -/
namespace Three.WeakRank
noncomputable section
open RealPhase TailFlight LaunchChart MassForm ImpulseBridge CombineShifts Filter Topology
variable {m : Data} {p : State} {k d ν : ℝ}


def timing (m : Data) (p y : State) : Row :=
  -((test m y).comp (ImpulseGeometry.slice p.2).toContinuousLinearMap)

theorem timing_apply (m : Data) (p y : State) (u : Input) :
    timing m p y u = omega m y (ImpulseGeometry.slice p.2 u) := by
  change -omega m (ImpulseGeometry.slice p.2 u) y = _
  rw [skew m y,neg_neg]

variable {ι : Type} [Fintype ι]

theorem squares (m : Data) (p : State) (Y : ι → State) (u : Input) :
    test m (ImpulseGeometry.slice p.2 u)
      (assemble (fun i => timing m p (Y i)) Y Finset.univ u) =
      ∑ i, (omega m (Y i) (ImpulseGeometry.slice p.2 u))^2 := by
  simp only [assemble,sum_apply,ContinuousLinearMap.smulRight_apply,
    map_sum,map_smul,smul_eq_mul,test_apply,timing_apply,pow_two]

theorem gram (Y : ι → State)
    (h : Function.Injective (fun u : Input => fun i => omega m (Y i) (ImpulseGeometry.slice p.2 u))) :
    Function.Injective (assemble (fun i => timing m p (Y i)) Y Finset.univ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u e
  have a := squares m p Y u
  rw [e,map_zero] at a
  apply h
  funext i
  have v := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => sq_nonneg (omega m (Y i) (ImpulseGeometry.slice p.2 u)))).mp a.symm i
      (Finset.mem_univ i)
  have w : omega m (Y i) (ImpulseGeometry.slice p.2 u)=0 := sq_eq_zero_iff.mp v
  exact w.trans ((timing_apply m p (Y i) 0).symm.trans (map_zero _)).symm

end
end Three.WeakRank
