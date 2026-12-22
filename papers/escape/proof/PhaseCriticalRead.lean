import PhaseCriticalRotation

/-! Zero eccentricity, with exact Kepler readings in the original first-edge convention. -/
namespace Three.PhaseCritical
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseMinimum 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}

lemma centered (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m (threshold m t ℓ) ℓ t true e) :
    Ruler.x r.1.pair ⋆₃ Ruler.x r.2.pair=0 ∧
    LineKepler.radius r*(Ruler.x r.2.pair ⋆₃ Ruler.x r.2.pair)=Ruler.μ m (PhaseExclusion.middle t) := by
  obtain ⟨a,g⟩:=not_or.mp (PhaseMinimum.euler l w i).1
  have k:=not_ne_iff.mp a
  have f:=not_ne_iff.mp g
  obtain ⟨o,d⟩:=velocity l w i
  constructor
  · rw [project k,project f,mul_dot,dot_mul,o,mul_zero,mul_zero]
  apply mul_right_cancel₀ (show twin m t≠0 from (Axial.positive _ _).ne')
  rw [force w,radius k,project f,mul_dot,dot_mul,←d]
  have y:=sq_abs (scale t)
  rw [show |scale t|^3=|scale t| * scale t^2 by rw [pow_succ',y]]
  ring

theorem readings (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m (threshold m t ℓ) ℓ t true e) :
    let k:=Ruler.μ m (PhaseExclusion.middle t)
    LineKepler.eccentric k r=0 ∧ LineKepler.energy k r=
      -k/(|scale t| * PhaseMinimum.size m t ℓ) := by
  dsimp only
  obtain ⟨o,d⟩:=centered l w i
  have a:=LineKepler.radius_ne i.1.1
  constructor
  · rw [LineKepler.eccentric,Hodograph.eccentric,LineKepler.moment,double_cross,
      dot_comm (Ruler.x r.2.pair) (Ruler.x r.1.pair),o,zero_smul,sub_zero,←d,
      mul_comm (LineKepler.radius r),mul_smul,LineKepler.expand i.1.1,sub_self]
  obtain ⟨_,k,z,_⟩:=(critical l w).mp i
  have f:=(radius z).trans (congrArg (fun x=>|scale t| * x) k)
  rw [←f,LineKepler.energy,Hodograph.energy,←d]
  field_simp
  ring

end
end Three.PhaseCritical
