import ExitEntryFinal

/-! Two scalar mean values compare the present velocity with the dyadic secant. -/
namespace Three.ExitSpeed
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {Q V A : ℝ→ℝ} {u : ℝ}


lemma diff {e : ℝ} (h : 0<t) (d : ∀ x : ℝ,t≤x→HasDerivAt Q (V x) x)
    (b : ∀ x : ℝ,t≤x→HasDerivAt V (A x) x)
    (p : ∀ x : ℝ,t≤x→|x*A x|<e) :
    |(Q (2*t)-Q t)/t - V t| < e := by
  have a : t<2*t:=by linarith
  obtain ⟨s,hs,k⟩:=exists_hasDerivAt_eq_slope Q V a
    (fun x hx=>(d x hx.1).continuousAt.continuousWithinAt)
    (fun x hx=>d x hx.1.le)
  rw [show 2*t-t=t by ring] at k
  obtain ⟨r,hr,w⟩:=exists_hasDerivAt_eq_slope V A hs.1
    (fun x hx=>(b x hx.1).continuousAt.continuousWithinAt)
    (fun x hx=>b x hx.1.le)
  have m:=p r hr.1.le
  have j:V s-V t = (s-t)*A r:=
    ((eq_div_iff (sub_pos.mpr hs.1).ne').mp w).symm.trans (mul_comm _ _)
  rw [←k,j,abs_mul,abs_of_pos (sub_pos.mpr hs.1)]
  rw [abs_mul,abs_of_pos (h.trans hr.1)] at m
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show s-t≤r by linarith [hs.2,hr.1]) (abs_nonneg _)) m

end
end Three.ExitSpeed
