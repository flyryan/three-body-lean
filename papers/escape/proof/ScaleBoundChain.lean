import ScaleBoundStretch

/-! Homogenizing any witness preserves strict inclusions of ideals before contraction. -/
namespace Three.ScaleBound
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Polynomial
variable {I J : Ideal R} {P : R} {S : Set Snapshot}


lemma representative (p : R) : ∃ f : R[X], ∀ {I : Ideal R}, I.IsPrime →
    (f∈raised I ↔ p∈I) := by
  obtain ⟨f,n,e⟩ := clear p
  refine ⟨f,?_⟩
  intro I i
  change Polynomial.map (Ideal.Quotient.mk I) (sweep f)=0 ↔ _
  rw [e,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    mul_eq_zero,or_iff_right (pow_ne_zero n X_ne_zero),C_eq_zero,Ideal.Quotient.eq_zero_iff_mem]

lemma strict (i : I.IsPrime) (j : J.IsPrime) (a : I<J) : raised I<raised J := by
  refine lt_of_le_not_ge (mono a.le) ?_
  intro b
  apply a.not_ge
  intro p k
  obtain ⟨f,w⟩ := representative p
  exact (w i).mp (b ((w j).mpr k))

lemma reflected (j : J.IsPrime) (n : ℕ) (a : (raised J).height≤n) : J.height≤n := by
  induction n using Nat.strong_induction_on generalizing J with
  | ind n ih =>
    have := raised_prime j
    apply Ideal.height_le_iff.mpr
    intro I i b
    have d := raised_prime i
    have k := Ideal.height_le_iff.mp a _ d (strict i j b)
    have g := ENat.natCast_toNat (Ideal.height_ne_top d.ne_top)
    exact (ih _ (Nat.cast_lt (α:=ℕ∞) |>.mp (g.trans_lt k)) i g.ge).trans_lt (g.trans_lt k)

theorem lower (j : J.IsPrime) : J.height≤(raised J).height := by
  have g := ENat.natCast_toNat (Ideal.height_ne_top (raised_prime j).ne_top)
  exact (reflected j _ g.ge).trans g.le

end
end Three.ScaleBound
