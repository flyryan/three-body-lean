import CycleTipsDirection

/-! The two new columns at infinity are obtained by the same fixed linear substitution. -/
namespace Three.CycleTips
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid ImpulseSieve CycleMass
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


lemma limit (l : Tendsto (fun t=>t⁻¹ • (p t).pair) atTop (𝓝 b)) :
    Tendsto (fun t=>t⁻¹ • (CycleMass.body (p t)).pair) atTop (𝓝 (move b)) := by
  apply tendsto_pi_nhds.mpr
  rintro (i|i)
  · have a := tendsto_pi_nhds.mp l (.inr i)
    change Tendsto _ _ (𝓝 (edgeAt b .y i))
    rw [at_y]
    exact a
  have a := tendsto_pi_nhds.mp l (.inl i)
  have c := tendsto_pi_nhds.mp l (.inr i)
  change Tendsto _ _ (𝓝 (-edgeAt b .z i))
  rw [at_z,Pi.add_apply,at_x,at_y]
  refine (a.add c).neg.congr' (Eventually.of_forall fun t=>?_ )
  simp only [Pi.smul_apply,smul_eq_mul,Triple.pair,CycleMass.body,pack,Sum.elim_inl,
    Sum.elim_inr,Pi.sub_apply]
  ring

def ordinary (b : Point) : Prop :=
  pole b≠0 ∧ ¬(speed b .x=speed b .y ∧ speed b .y=speed b .z)

theorem window (h : ordinary b) : Window b ∨ Window (move b) ∨ Window (move (move b)) := by
  obtain ⟨a,c,e⟩:=lengths b
  obtain ⟨f,g,k⟩:=lengths (move b)
  by_cases j : speed b .x=speed b .y
  · have n : speed b .y≠speed b .z := fun t=>h.2 ⟨j,t⟩
    exact Or.inl ⟨h.1,by rw [j];exact n,n⟩
  by_cases r : speed b .z=speed b .x
  · right;right
    exact ⟨by rw [normal,normal];exact h.1,by rw [f,c,k,a,r];exact j,
      by rw [g,e,k,a];exact j⟩
  right;left
  exact ⟨by rw [normal];exact h.1,by rw [a,e];exact Ne.symm j,by rw [c,e];exact r⟩

end
end Three.CycleTips
