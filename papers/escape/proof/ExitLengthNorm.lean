import ExitLengthParity

/-! Sign conjugates carry a nonzero equation to a nonzero equation in squared sides. -/
namespace Three.ExitLength
noncomputable section
open RealPhase
open MvPolynomial
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane RealPhase.Data ExitScalene ExitEventually
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {p u : ℝ → Triple}


theorem step (i : Edge) (a : f≠0) :
    ∃ g : MvPolynomial Edge ℝ, g≠0 ∧
      ∀ x : Edge→ℝ,eval x f=0 → eval (squareAt i x) g=0 := by
  obtain ⟨e,o,k⟩:=parts i f
  let g := e^2-X i*o^2
  have h (x : Edge→ℝ) :
      eval (squareAt i x) g=eval x (f * changeSign i f) := by
    have q : squareAt i (reflectAt i x)=squareAt i x := by
      funext j
      by_cases l : j=i <;> simp [reflectAt,squareAt,l]
    unfold g
    rw [map_sub,map_pow,map_mul,map_pow,eval_X,map_mul,reflected,k,k,q,
      show squareAt i x i=x i^2 by simp [squareAt],
      show reflectAt i x i= -x i by simp [reflectAt]]
    ring
  refine ⟨g,?_,fun x b=>by rw [h,map_mul,b,zero_mul]⟩
  intro b
  apply mul_ne_zero a (never_zero i a)
  apply MvPolynomial.funext
  intro x
  rw [←h,b,map_zero,map_zero]

theorem transport (a : f≠0) :
    ∃ g : MvPolynomial Edge ℝ, g≠0 ∧
      ∀ x : Edge→ℝ,eval x f=0 → eval (fun j=>x j^2) g=0 := by
  obtain ⟨u,b,p⟩:=step .x a
  obtain ⟨v,c,q⟩:=step .y b
  obtain ⟨w,d,r⟩:=step .z c
  refine ⟨w,d,fun x k=>?_⟩
  have t : squareAt .z (squareAt .y (squareAt .x x)) = (fun j=>x j^2) := by
    funext j
    cases j <;> rfl
  rw [←t]
  exact r _ (q _ (p _ k))

end
end Three.ExitLength
