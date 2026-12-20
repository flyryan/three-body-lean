import RelativeZeros

/-! The zero-angular example is algebraic relative to the ordinary
physical energy surface.  A finite list of Cartesian polynomials suffices. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable {m : Data} {h : ℝ} {S : Set Snapshot}

lemma finite_ordinary (S : Set Snapshot) :
    ∃ (n : ℕ) (f : Fin n → CartesianRing), ∀ r, ordinaryZeros S r ↔
      ∀ i, eval (cartVars r) (f i)=0 := by
  obtain ⟨n,f,v⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian (cartEquations S))
  have e : Ideal.span (Set.range f)=cartEquations S := v
  refine ⟨n,f,fun r => ?_⟩
  change cartEquations S≤RingHom.ker (eval (cartVars r)) ↔ _
  rw [←e,Ideal.span_le,Set.range_subset_iff]
  exact Iff.rfl

def algebraicOnEnergy (m : Data) (h : ℝ) (S : Set Snapshot) :=
  ∃ (n : ℕ) (f : Fin n → CartesianRing), ∀ r, m.Valid r →
    (r∈S ↔ m.energy r.1 r.2=h ∧ ∀ i, eval (cartVars r) (f i)=0)

lemma exact_on_energy (a : ∀ t∈S, m.Valid t) (e : ∀ t∈S, m.energy t.1 t.2=h)
    (alg : Zeros (equationsOf S)=relative '' S) : m.algebraicOnEnergy h S := by
  obtain ⟨n,f,k⟩ := finite_ordinary S
  exact ⟨n,f,fun r ok => (cartesian_exact a e alg ok).trans
    (and_congr_right fun _ => k r)⟩

theorem algebraic_fifth_iff_zero (m : Data) (h : ℝ) (ℓ : V ℝ) :
    (∃ S : Set Snapshot, (∀ r∈S, m.Valid r) ∧ m.algebraicOnEnergy h S ∧
      (∀ r∈S, m.angular r.1 r.2=ℓ) ∧ m.Persists S ∧
      (cartEquations S).IsPrime ∧ (cartEquations S).height=5) ↔ ℓ=0 := by
  constructor
  · rintro ⟨S,a,⟨_,_,b⟩,v,s,p,t⟩
    exact (m.cartesian_prime_fifth_iff_zero h ℓ).mp
      ⟨S,a,fun r k => ((b r (a r k)).mp k).1,v,s,p,t⟩
  · rintro rfl
    obtain ⟨S,t⟩ := m.axis_branch h
    have := t.component.1.1
    exact ⟨S,t.valid,exact_on_energy t.valid t.energy t.exactSet,t.angular,t.persists,
      by rw [cart_comap t.valid];infer_instance,(cartesian_count t.valid).trans t.height⟩

#print axioms finite_ordinary
#print axioms exact_on_energy
#print axioms algebraic_fifth_iff_zero
end
end Three.RealPhase.Data
