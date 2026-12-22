import TurnRationalAway

/-! Identify the angular prime, with fixed and nonvanishing geometric data. -/
namespace Three.TurnRational
noncomputable section
open TurnField TurnRead TurnProject IsoCover IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ : K[X] →+* E} {D Z : E → E} {δ : K → K} {p : K[X]}
  {A H U W F x : E} {N : ℕ} {c : ℕ → E} {S : Subring E}
  {a b h u v r s w σ B : K}


variable (t : LineField.Chart φ D Z δ)
include t

theorem identify (j : Prime p) (h : p∣X-C w) :
    (place t w).S=atPrime φ j := by
  have l := (j.irreducible.associated_of_dvd (prime_X_sub_C w).irreducible h).dvd_dvd
  exact le_antisymm (transfer t.inj (prime_X_sub_C _) j h)
    (transfer t.inj j (prime_X_sub_C _) l.2)

theorem places (g : Fixed δ a b h u v r s) (j : Prime p)
    (l : TurnAxis.gap φ (base φ a b) σ*(φ (C w)*field φ u v r s)∉atPrime φ j) :
    ∃ i:K, i≠0 ∧ δ i=0 ∧ read a b i≠0 ∧ (place t i).S=atPrime φ j := by
  by_cases e : p∣X-C u
  · exact ⟨u,g.nz,g.du,g.baseu,identify t j e⟩
  by_cases d : p∣X-C v
  · exact ⟨v,g.nz',g.dv,g.basev,identify t j d⟩
  by_cases m : p∣X-C 1
  · exact ⟨1,one_ne_zero,t.dz.one,g.base1,identify t j m⟩
  by_cases k : p∣X-C (-1)
  · exact ⟨-1,by norm_num,by rw [t.dz.neg,t.dz.one,neg_zero],g.base2,identify t j k⟩
  exfalso
  apply l
  rw [mul_left_comm,field,mul_add]
  exact (atPrime φ j).mul_mem (image _ _ _) ((atPrime φ j).add_mem
    (finite_pair t j e d a b r σ) (finite_pair t j m k a b s σ))

end
end Three.TurnRational
