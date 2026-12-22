import IsoCoefficientFinal

/-! The square roots and the two weights inside a closed constant field. -/
namespace Three.IsoFlex
noncomputable section
open ZPlane LogPole LinePole IsoRatio IsoConic
variable {E : Type*} [Field E] [CharZero E] {c : ℝ →+* E} {e : ℝ} {F W : E → E}
  {x y u v R α γ I k j : E}


variable {K : Type*} [Field K] {ι : K →+* E}

omit [CharZero E] in
lemma choose [IsAlgClosed K] {g : K} (ng : g≠0) (nb : g-1≠0) :
    ∃ a b d : K, IsoParameters.Shape b d ∧
      IsoConic.Frame (ι a) (ι b) (ι d) ∧ (ι b)^2=ι g := by
  obtain ⟨a,f⟩:=IsAlgClosed.exists_pow_nat_eq (-1:K) zero_lt_two
  obtain ⟨b,v⟩:=IsAlgClosed.exists_pow_nat_eq g zero_lt_two
  obtain ⟨d,t⟩:=IsAlgClosed.exists_pow_nat_eq (g-1) zero_lt_two
  have n : b≠0:=fun h=>ng (v.symm.trans (by rw [h];ring))
  have q : d≠0:=fun h=>nb (t.symm.trans (by rw [h];ring))
  have w : IsoParameters.Shape b d := ⟨n,q,by rw [v,t]⟩
  exact ⟨a,b,d,w,⟨IsoCoefficient.shape_map w,by rw [←map_pow,f,map_neg,map_one]⟩,
    by rw [←map_pow,v]⟩

lemma energy_fixed (m : Motion c e F x y u v R α γ) :
    F (IsoPositions.energy α (c e) x R u v / 2)=0 := by
  rw [quotient m.law (by norm_num : (2:E)≠0),IsoPositions.conserved m,LineWall.digit m.law]
  ring

omit [CharZero E] in
lemma weight_ne (m : Motion c e F x y u v R α γ) (g : IsoConic.Frame I k j) :
    eta I k j α (c e)≠0 := by
  have b : c e≠0 := (map_ne_zero_iff _ c.injective).mpr m.pos.ne'
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr g.ne)
    g.nj) m.na) b) g.nk

end
end Three.IsoFlex
