import CartesianGap

/-! The Cartesian conclusion holds on every irreducible component, even
when the prescribed family also has components of other dimensions. -/
namespace Three.RealPhase.Data
noncomputable section
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {P : Ideal CartesianRing}

theorem cart_level_min (m : Data) (h : ℝ) (l : ℓ≠0) :
    4≤((m.joint h ℓ).comap cartIn).height := by
  rw [cart_height,Ideal.height_eq_inf_minimalPrimes]
  exact le_iInf₂ fun Q q => (any_joint_height l q).ge

theorem cartesian_component (a : ∀ r∈S, m.Valid r)
    (e : ∀ r∈S, m.energy r.1 r.2=h) (v : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (l : ℓ≠0) (s : m.Persists S) (p : P∈(cartEquations S).minimalPrimes) (t : P.height≤5) :
    P.height=4 ∧ P∈((m.joint h ℓ).comap cartIn).minimalPrimes := by
  rw [cart_comap a] at p
  obtain ⟨Q,q,rfl⟩ := Ideal.exists_minimalPrimes_comap_eq _ _ p
  rw [cart_height] at t
  obtain ⟨w,j⟩ := orbit_component a e v l s q t
  have k := (cart_height Q).trans w
  have := p.1.1
  have : (Q.comap cartIn).FiniteHeight := ⟨Or.inr (by rw [k];simp)⟩
  exact ⟨k,Ideal.mem_minimalPrimes_of_height_le (Ideal.comap_mono j.1.2)
    (k.le.trans (m.cart_level_min h l))⟩

theorem cartesian_no_fifth_component (a : ∀ r∈S, m.Valid r)
    (e : ∀ r∈S, m.energy r.1 r.2=h) (v : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (l : ℓ≠0) (s : m.Persists S) (p : P∈(cartEquations S).minimalPrimes) :
    P.height≠5 := by
  intro k
  have q := (cartesian_component a e v l s p k.le).1
  rw [k] at q
  norm_num at q

#print axioms cartesian_component
#print axioms cartesian_no_fifth_component
end
end Three.RealPhase.Data
