import ShearDistance

/-! All four linear changes of the two columns act on the position ideal in the two-parameter case. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot} {φ : Phase →+* E}


open MvPolynomial

lemma arbitrary (a b c d : ℝ) : Restriction.Holds ⊥ a b c d := by
  let x := fun i => MvPolynomial.C a*Xd i+MvPolynomial.C b*Yd i
  let y := fun i => MvPolynomial.C c*Xd i+MvPolynomial.C d*Yd i
  let v := pack x y
  refine ⟨derivVec v,deriv_law v,derivVec_C v,?_,fun i => derivVec_X v (.inl i),
    fun i => derivVec_X v (.inr i)⟩
  intro p l
  rw [Ideal.mem_bot] at l ⊢
  rw [l,(deriv_law v).zero]

lemma all (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (n : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+4) :
    Restriction.All (positionEquations S) := by
  by_cases a : positionEquations S=⊥
  · rw [a]
    exact ⟨arbitrary _ _ _ _,arbitrary _ _ _ _,arbitrary _ _ _ _,arbitrary _ _ _ _⟩
  have v : ∀ r∈S, m.Valid r := fun _ i => (s i).1
  have g := Tilt.pos_prime s p
  have b : 1≤(positionEquations S).height := by
    have e := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr a)
    exact (le_add_self).trans e
  let d := (positionEquations S).height-1
  have f : d≠⊤ := ne_of_lt (tsub_le_self.trans_lt
    (lt_top_iff_ne_top.mpr (Ideal.height_ne_top g.ne_top)))
  have e : d+1=(positionEquations S).height := tsub_add_cancel_of_le b
  have z := (same_prime s).mp p
  have j : Freedom.Full m h ℓ (equationsOf S) := by
    refine ⟨z,⟨d,f,?_,?_⟩,level_below s,Freedom.tri s n⟩
    · rw [←Tilt.proj_eq v,e]
    rw [←cartesian_count v,e,k,show (4:ℕ∞)=1+1+1+1 by norm_num,
      ←add_assoc,←add_assoc,←add_assoc]
  rw [Tilt.proj_eq v]
  exact Freedom.all_moves j ⟨⟨z,le_rfl⟩,fun _ t _ => t.2⟩ v (invariant_set v u)

end
end Three.Shear
