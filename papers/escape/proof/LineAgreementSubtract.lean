import LineAgreementFixed

/-! At the origin a putative double pole is impossible -/
namespace Three.LineAgreement
noncomputable section
open ZPlane LinePole LineField LogPole Polynomial Locus LineTriple LineCompare
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {z b s k x d : K} {N : ℕ} {c : ℕ → E} {A B F : Ray K} {S : Subring K}


omit [CharZero K] in
lemma clear (h : z ≠ 0) (e : condition δ z s k N A B F) :
    (A.a*(2*s-z*δ s) - δ k)*z^2 + (N:K)*total A B F = 0 := by
  unfold condition at e
  have q := congrArg (fun r => r * z^2) e
  rwa [add_mul,div_mul_cancel₀ _ (pow_ne_zero 2 h),zero_mul] at q

theorem agree (o : Origin δ z S) (g : LineTriple.Good δ z b A B F) (m : 0 < N)
    (e : condition δ z (b*ratio δ d) k N A B F)
    (f : condition δ z (b*ratio δ d) k N B F A) :
    total A B F = total B F A := by
  have q : δ ((N:K)*(total A B F-total B F A)) = 0 := by
    rw [prodD o.law,number o.law,o.law.sub,fixed_total o.law g,fixed_total o.law g.next]
    ring
  have r : Multiple S z ((N:K)*(total A B F-total B F A)) := by
    refine ⟨_, S.mul_mem (S.sub_mem (o.regular g.mid.da) (o.regular g.left.da))
      (o.bound g.db d), ?_⟩
    linear_combination (clear o.ne e) - (clear o.ne f)
  have v : (N:K) ≠ 0 := by exact_mod_cast m.ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (o.zero q r)).resolve_left v)

end
end Three.LineAgreement
