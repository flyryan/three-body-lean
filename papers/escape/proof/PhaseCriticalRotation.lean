import PhaseCriticalProjection

/-! The base rotates orthogonally at the circular speed fixed by the effective potential. -/
namespace Three.PhaseCritical
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

lemma base_motion (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m (threshold m t ℓ) ℓ t true e) :
    B t r.2.pair=SpinRates.drift (B t r.1.pair) (turn m t true ℓ) := by
  have f:=PhaseRates.around m t true ℓ (B t r.1.pair) 0 0
  rw [zero_smul,zero_add,←((critical l w).mp i).2.2.2] at f
  exact f

lemma velocity (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m (threshold m t ℓ) ℓ t true e) :
    B t r.1.pair ⋆₃ B t r.2.pair=0 ∧
    RealPhase.dist r.1.pair t*(B t r.2.pair ⋆₃ B t r.2.pair)*twin m t=
      2*PhasePotential.sum m t := by
  obtain ⟨k,a,_⟩:=(critical l w).mp i
  refine ⟨by rw [base_motion l w i,SpinRates.perpendicular],?_⟩
  have d:ℓ ⋆₃ B t r.1.pair=0:=k.2.2.1.2
  have g:=drift_sq m t true (base_valid k) d
  change mu m t false*(_ ⋆₃ _)=_ at g
  rw [←base_motion l w i,PhaseKinetic.base w,←base_sq t r.1.pair,a] at g
  have o:=size_pos m t l
  have z:size m t ℓ*PhasePotential.sum m t=2*toll m t true ℓ:=
    div_mul_cancel₀ _ (sum_pos m t).ne'
  rw [a]
  apply mul_left_cancel₀ o.ne'
  have u:=(eq_div_iff (pow_ne_zero 2 o.ne')).mp g
  linear_combination 2*u-2*z

lemma radius (a : Axial.H t r.1.pair=0) :
    LineKepler.radius r=|scale t| * RealPhase.dist r.1.pair t := by
  have q:len (B t r.1.pair)=RealPhase.dist r.1.pair t:=by
    rw [len,←base_sq,Real.sqrt_sq (d_nn _ _)]
  rw [LineKepler.radius,project a,Ruler.stretch,q]

end
end Three.PhaseCritical
