import PhaseLaunchFinal

/-! Both signs of the axial rate are available above the rotating-base threshold. -/
namespace Three.PhaseAnchor
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve PhaseMinimum
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ}

def Available (m : Data) (h : ℝ) (t : Edge) (j : Bool) (ℓ : V ℝ) : Prop :=
  ∃ A D R : ℝ, 0<A ∧ 0<R ∧ R^2=A^2+D^2 ∧ width j A D≠0 ∧
    0<budget m h t j ℓ A D R 0

lemma surplus (l : ℓ≠0)
    (u : toll m t j ℓ / width j A D^2 < h+core m t/A+flank m t/R) :
    0<budget m h t j ℓ A D R 0 := by
  simp only [budget,zero_pow (by decide:2≠0),mul_zero,sub_zero]
  exact div_pos (mul_pos zero_lt_two (sub_pos.mpr u)) (coefficient m t j l)

theorem base (l : ℓ≠0) (g : threshold m t ℓ<h) :
    Available m h t true ℓ := by
  have p:=size_pos m t l
  refine ⟨size m t ℓ,0,size m t ℓ,p,p,by ring,p.ne',surplus l ?_⟩
  have u : (h+PhasePotential.sum m t/size m t ℓ)*size m t ℓ^2-toll m t true ℓ=
      (h-threshold m t ℓ)*size m t ℓ^2 :=
    at_optimal (sum_pos m t) (toll_pos m t true l) h
  have z:=mul_pos (sub_pos.mpr g) (pow_pos p 2)
  rw [←u,PhasePotential.sum,add_div,←add_assoc] at z
  exact (div_lt_iff₀ (pow_pos p 2)).mpr (sub_pos.mp z)

end
end Three.PhaseAnchor
