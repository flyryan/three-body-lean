import ResidualIntegral

/-! An extra invariant equation would therefore force a rational
first integral on the residual level, algebraically independent of
all three angular components there. -/
namespace Three.RealPhase.Data
noncomputable section
variable (m : Data) (c : ℝ)

abbrev ResidualRing := Three.hypersurface (m.productLevel c)
def angularClass : Angles →+* m.ResidualRing c :=
  (cut (m.productLevel c)).comp m.angleMap
lemma angularClass_apply (a) : m.angularClass c a=cut (m.productLevel c) (m.angleMap a) := rfl

lemma prod_span : (Ideal.span {m.productLevel c}).IsPrime :=
  (Ideal.span_singleton_prime (m.prod_prime c).ne_zero).mpr (m.prod_prime c)

variable {m c} {J : Ideal (Poly K)}

lemma Candidate.angle_inj (t : m.Candidate c J) : Function.Injective (m.angularClass c) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a z
  apply t.free
  obtain ⟨q,e⟩ := cut_zero.mp (show cut (m.productLevel c) (m.angleMap a)=0 from z)
  rw [e]
  exact J.mul_mem_right _ t.level

lemma Candidate.dense {p : Poly K} (t : m.Candidate c J) (u : p∈J) :
    ∀ a∈(m.angularClass c).range, cut (m.productLevel c) p∣a → a=0 := by
  rintro _ ⟨q,rfl⟩ h
  have e : m.angleMap q∈J := by
    rw [←cut_mem t.level]
    exact Ideal.mem_of_dvd _ h ((cut_mem t.level).mpr u)
  rw [t.free q e,map_zero]

theorem Candidate.no_polynomial {p : Poly K} (t : m.Candidate c J) (u : p∈J)
    (n : ¬m.productLevel c∣p) (q : Polynomial Angles)
    (h : m.productLevel c∣q.eval₂ m.angleMap p) : q=0 := by
  have _i := m.prod_span c
  apply System.into_closed (A:=m.ResidualRing c)
  intro E _ _ ψ inj
  let r := cut (m.productLevel c) p
  let k := ψ.comp (m.angularClass c)
  have a := inj.comp t.angle_inj
  have z : (q.map k).eval (ψ r)=0 := by
    have y := congrArg ψ (cut_zero.mpr h)
    rw [Polynomial.hom_eval₂,Polynomial.hom_eval₂,map_zero] at y
    rw [Polynomial.eval_map]
    exact y
  have b (i) : (q.map k).coeff i∈(m.angularClass c).range.map ψ := by
    rw [Polynomial.coeff_map]
    exact ⟨_,⟨q.coeff i,rfl⟩,rfl⟩
  have j := no_relation ψ inj (m.angularClass c).range r r (fun v => n (cut_zero.mp v))
    (dvd_refl _) (t.dense u) _ b z
  exact Polynomial.map_injective k a (j.trans (Polynomial.map_zero k).symm)

theorem fifth_independent_integral {h : ℝ} {ℓ : V ℝ} (l : ℓ≠0) (f : m.fifth h ℓ) :
    let c := h*(ℓ ⋆₃ ℓ)
    ∃ J, m.Candidate c J ∧
      ∃ p∈J, ¬m.productLevel c∣p ∧ m.productLevel c∣m.system.flow p ∧
        ∀ q : Polynomial Angles, m.productLevel c∣q.eval₂ m.angleMap p → q=0 := by
  obtain ⟨J,t,p,u,n,z⟩ := fifth_integral l f
  exact ⟨J,t,p,u,n,z,t.no_polynomial u n⟩

#print axioms fifth_independent_integral
end
end Three.RealPhase.Data
