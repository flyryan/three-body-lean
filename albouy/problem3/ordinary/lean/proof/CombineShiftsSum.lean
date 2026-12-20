import CombineShiftsAppend

/-! Independent controls of one variation each, composed at fixed coupling. -/
namespace Three.CombineShifts
noncomputable section
open RealPhase TailFlight TailPair LaunchChart EndJump EndLoop FreeTangent Filter Topology
variable {m : Data} {k d ν : ℝ} {x v z : State}


variable {ι : Type} {Y : ι → State}

def assemble (L : ι → Row) (V : ι → State) (S : Finset ι) : Mat :=
  ∑ i ∈ S, (L i).smulRight (V i)

def matrix (P : ∀ i : ι, Variation m x (Y i)) (L : ι → Row) (S : Finset ι) (k : ℝ) :=
  assemble L (fun i => (P i).derivative k) S

theorem composed (P : ∀ i : ι, Variation m x (Y i)) (L : ι → Row) (S : Finset ι) :
    ∀ᶠ k in 𝓝 (0:ℝ), Disk m k x (matrix P L S k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [matrix,assemble,Finset.sum_empty]
    exact Eventually.of_forall fun _ => start _ _ _
  | @insert i u n h =>
    filter_upwards [ready (P i),h] with k t r
    rw [matrix,assemble,Finset.sum_insert n]
    exact append t (L i) r

theorem matrix_zero (P : ∀ i : ι, Variation m x (Y i)) (L : ι → Row) (S : Finset ι) :
    matrix P L S 0=0 := by
  unfold matrix assemble
  apply Finset.sum_eq_zero
  intro i _
  simp only [(P i).initial_zero]
  apply ContinuousLinearMap.ext
  intro z
  exact smul_zero ((L i) z)

theorem matrix_rate (P : ∀ i : ι, Variation m x (Y i)) (L : ι → Row) (S : Finset ι) :
    HasDerivAt (matrix P L S) (assemble L Y S) 0 := by
  have g (i : ι) : HasDerivAt (fun k => (L i).smulRight ((P i).derivative k))
      ((L i).smulRight (Y i)) 0 :=
    (ContinuousLinearMap.smulRightL ℝ Input State (L i)).hasFDerivAt.comp_hasDerivAt
      0 (P i).first_order
  exact HasDerivAt.fun_sum (u:=S) (A:=fun i k => (L i).smulRight ((P i).derivative k))
    (A':=fun i => (L i).smulRight (Y i)) (fun i _ => g i)

end
end Three.CombineShifts
