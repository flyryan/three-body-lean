import ExitWitnessLimits

/-! Nonvacuity with prescribed absolute velocity limits, any masses and arbitrary positive gravity. -/
namespace Three.ExitWitness
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitScalene RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {d : ℝ} {p u : ℝ→Triple} {w : Triple}


theorem prescribed (m : Data) (w : Triple) (h : w.apart) :
    ∃ I : Set ℝ,∃ p u : ℝ → Triple,
      Newton m I p u ∧ Ici (0:ℝ)⊆I ∧
      tends (fun t=>ScaleRay.times3 t⁻¹ (p t)) w ∧ tends u w := by
  obtain ⟨k,d,H,r,l⟩:=chart m (w.admissible.mpr h)
  have one : (1:ℝ)^2=1:=one_pow _
  let z := run m k w.pair 0 H 1 d 1
  let a := w.a-(m.body w.pair).a
  have t : Tendsto (fun t=>(z t).2) atTop (𝓝 w.pair) := by
    simpa only [one_mul,one_smul] using TailFlight.velocity w.pair 0 H r one
  refine ⟨times 1 d 1,_,_,newton (TailFlight.ordinary l r one) a,?_,?_,?_⟩
  · intro t h
    simpa only [one_mul] using r.ray one t h
  · simpa only [a,reconstruct] using slope m a (limit l r)
  · simpa only [a,reconstruct] using combined m a t

theorem attained (m : Data) (w : Triple) (h : Scalene w.pair) :
    ∃ I : Set ℝ,∃ p u : ℝ → Triple,
      Newton m I p u ∧ Ici (0:ℝ)⊆I ∧
      tends (fun t=>ScaleRay.times3 t⁻¹ (p t)) w ∧ tends u w ∧
      ∀ f : MvPolynomial Edge ℝ, f≠0 →
        {t : ℝ | 0≤t ∧ MvPolynomial.eval (ExitLength.readings (p t)) f=0}.Finite := by
  obtain ⟨I,p,u,c,d,a,b⟩:=prescribed m w (w.admissible.mp h.apart)
  refine ⟨I,p,u,c,d,a,b,fun f n=>?_⟩
  have j : ∀ᶠ t in atTop,t∈I := (eventually_ge_atTop (0:ℝ)).mono fun _ q=>d q
  exact ExitLength.cartesian c j h a.1 a.2.1 a.2.2 n (d (Set.mem_Ici.mpr le_rfl))

end
end Three.ExitWitness
