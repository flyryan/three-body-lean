import PoleTestRadii

/-! A single common power suffices for any pair of phase polynomials. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
open RealPhase MvPolynomial
variable (p : Site)


theorem location (i : Idx) : p.Reduced (MvPolynomial.C (Q i)) := by
  rcases i with i|i
  · refine ⟨0,_,p.innerX i,fun w d => ?_⟩
    rw [legal_observe d,at_C,value_Q,pow_zero,one_mul]
    rfl
  refine ⟨1,_,p.legs (-p.α) i,fun w d => ?_⟩
  rw [legal_observe d,at_C,value_Q,pow_one]
  change p.leg (-p.α) w i = w.1 * (p.Y w - p.α • w.2.1) i
  rw [sub_eq_add_neg,←neg_smul,d.translate,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ d.sign.ne']

theorem velocities (i : Idx) : p.Reduced (X i) := by
  rcases i with i|i
  · refine ⟨0,_,p.innerV i,fun w d => ?_⟩
    rw [legal_observe d,at_X,pow_zero,one_mul]
    rfl
  refine ⟨0,_,(p.outside.sub (Adapted.smul (Ready.const p.α) p.innerV)) i,fun w d => ?_⟩
  rw [legal_observe d,at_X,pow_zero,one_mul]
  rfl

theorem reduces (f : Phase) : p.Reduced f := by
  refine Data.phase_generated p.small ?_ p.location p.radii p.reciprocal p.velocities f
  intro r
  change p.Reduced (MvPolynomial.C (line r))
  refine ⟨0,_,Ready.const r,fun w d => ?_⟩
  rw [legal_observe d,at_C,value_line,pow_zero,one_mul]

theorem divide (f g : Phase) :
    ∃ (d : ℕ) (F G : Space → ℝ), Ready p.O F ∧ Ready p.O G ∧
      ∀ w, p.Legal w → F w = w.1^d * observe (p.phase w) f ∧
        G w = w.1^d * observe (p.phase w) g := by
  obtain ⟨n,u,r,e⟩ := p.reduces f
  obtain ⟨m,v,q,i⟩ := p.reduces g
  refine ⟨n+m,_,_,(Ready.par.pow m).mul r,(Ready.par.pow n).mul q,fun w h => ?_⟩
  rw [e w h,i w h,pow_add]
  constructor <;> ring

end
end Three.PoleChart.Site
