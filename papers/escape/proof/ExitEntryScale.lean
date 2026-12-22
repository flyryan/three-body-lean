import ExitEntryInverse

/-! Restore the physical units of one observed state. -/
namespace Three.ExitEntry
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane 
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State}


def fits (m : Data) (x : State) : Prop :=
  ∃ v b g d H,Scalene v ∧ Scales m g d 1 ∧ Sol m g v b H ∧
    run m g v b H 1 d 1 0=x

def normalize (m : Data) (r : ℝ) (x : State) : Bundle := (m.G*r,r • x.1,x.2)

lemma actual (m : Data) {r : ℝ} (hr : 0<r) (e : Witness m (normalize m r x)) :
    fits m x := by
  obtain ⟨a,b,H,p,l,j⟩:=e
  refine ⟨a,b,m.G*r,r⁻¹,H,p,⟨inv_pos.mpr hr,one_pos,?_⟩,l,?_⟩
  · rw [one_pow,mul_one,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one]
  change entry m (m.G*r) a b H 1 = (r • x.1,x.2) at j
  rw [initial,j,TailPair.stretch]
  simp [inv_smul_smul₀ hr.ne']

lemma normalize_limit (m : Data)
    (p : Tendsto (fun t=>t⁻¹ • (z t).1) atTop (𝓝 v))
    (q : Tendsto (fun t=>(z t).2) atTop (𝓝 v)) :
    Tendsto (fun t=>normalize m (4*t⁻¹) (z t)) atTop (𝓝 (0,point v)) := by
  have s : Tendsto (fun t:ℝ=>m.G*(4*t⁻¹)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero.const_mul (4:ℝ)).const_mul m.G
  have e:=s.prodMk_nhds ((p.const_smul (4:ℝ)).prodMk_nhds q)
  simpa only [normalize,point,smul_smul] using! e

end
end Three.ExitEntry
