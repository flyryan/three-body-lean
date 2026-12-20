import PoleTestReduce

/-! Clearing the denominators of every physical distance and inverse distance. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable (p : Site)


theorem clearance (e : Edge) :
    ∃ (n : ℕ) (D : Space → ℝ), Ready p.O D ∧ (∀ z ∈ p.O, D (0,z) ≠ 0) ∧
      ∀ w, p.Legal w → D w = w.1^n * RealPhase.dist (p.phase w).1 e := by
  cases e with
  | x =>
    refine ⟨0,_,p.innerX.norm (fun _ k => valid k),fun _ k => (length_pos (valid k)).ne',?_⟩
    intro w d
    rw [phase]
    change len w.2.1 = w.1^0 * RealPhase.dist (p.pair w.2.1 (p.Y w)) .x
    rw [← p.read,RealPhase.Triple.dist_x,p.first,pow_zero,one_mul]
    rfl
  | y =>
    refine ⟨1,_,p.whole (-p.α),fun _ k => p.leg_ne (-p.α) k,?_⟩
    intro w d
    change _ = w.1^1 * RealPhase.dist (p.pair w.2.1 (p.Y w)) .y
    rw [← p.read,RealPhase.Triple.dist_y,p.second,sub_eq_add_neg,←neg_smul,pow_one]
    change _ = w.1 * len _
    rw [d.scale,mul_inv_cancel_left₀ d.sign.ne']
  | z =>
    refine ⟨1,_,p.whole p.β,fun _ k => p.leg_ne p.β k,?_⟩
    intro w d
    change _ = w.1^1 * RealPhase.dist (p.pair w.2.1 (p.Y w)) .z
    rw [← p.read,RealPhase.Triple.dist_z,p.third,pow_one]
    change _ = w.1 * len _
    rw [d.scale,mul_inv_cancel_left₀ d.sign.ne']

open RealPhase MvPolynomial

lemma radii (e : Edge) : p.Reduced (MvPolynomial.C (RealPhase.ρ e)) := by
  obtain ⟨n,D,a,_,f⟩ := p.clearance e
  refine ⟨n,D,a,fun w d => ?_⟩
  rw [legal_observe d,at_C,value_ρ,f w d]

lemma reciprocal (e : Edge) : p.Reduced (MvPolynomial.C (recip e)) := by
  obtain ⟨n,D,a,b,f⟩ := p.clearance e
  refine ⟨0,_,(Ready.par.pow n).mul (a.inv b),fun w d => ?_⟩
  rw [legal_observe d,at_C,value_inv,f w d,mul_inv,pow_zero,one_mul,
    mul_inv_cancel_left₀ (pow_ne_zero n d.sign.ne')]

end
end Three.PoleChart.Site
