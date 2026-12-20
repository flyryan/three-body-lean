import PoleChartRates
import PoleChartTide

/-! Variation of the leading speed in transverse directions. -/
namespace Three.PoleChart
noncomputable section
open Filter Topology PoleClock PoleEllipse
namespace Site


variable {p : Site} {z : State}

lemma rho_formula (p : Site) (z : State) :
    p.ρ z = (Real.sqrt (2*(p.h - p.e z)/p.ν/p.N z))⁻¹ := by
  rw [ρ,A,a,speed0]

lemma stationary (k : z ∈ p.O) (D : State)
    (v : HasDerivAt (fun t : ℝ => p.e (z+t • D)) 0 0)
    (b : HasDerivAt (fun t : ℝ => p.N (z+t • D)) 0 0) :
    fderiv ℝ p.ρ z D = 0 := by
  have h := (N_pos k).ne'
  have u := speedPos k
  rw [speed0] at u
  have a := (((v.const_sub p.h).const_mul 2).div_const p.ν).div b (by simpa using h)
  have c := a.sqrt (by simpa using u.ne')
  have r := c.inv (by simpa using (Real.sqrt_pos.2 u).ne')
  apply directional (p.rhoA z k).differentiableAt
  simp only [rho_formula]
  simp only [neg_zero,mul_zero,zero_div,zero_mul,sub_zero] at r
  exact r

lemma stationary_aux (k : z ∈ p.O) :
    fderiv ℝ p.ρ z (p.B (0,z)) = 0 := by
  apply stationary k
  · simpa only [e,energy,B,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      tide0,smul_zero,add_zero] using (hasDerivAt_const (0:ℝ) (p.e z))
  · let d := p.lift (0,z)
    have a : HasDerivAt (fun t : ℝ => p.n (z + t • p.B (0,z))) (p.tangent z) 0 := by
      have h := cross_rate (hasDerivAt_const (0:ℝ) (p.C z)) (affine z.2.2 d)
      rw [zero_cross,zero_add,show d = _ from p.lift0 z,cross_scaled] at h
      change HasDerivAt _ (p.tangent z) _ at h
      simpa only [n,C,biv,B,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
        tide0,lift0,smul_zero,add_zero] using h
    have q := dot_rate a a
    rw [zero_smul,add_zero,dot_comm (p.tangent z),perpendicular,zero_add] at q
    exact q

end Site

end
end Three.PoleChart
