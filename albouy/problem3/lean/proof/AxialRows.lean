import AxialGeneric

/-! The velocities tangent to two fixed axes are specified by two scalars.
Two non-proportional such velocities span all possibilities. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {t : Edge} {x y z : Idx → E} {w : Bool → V E}

def Along (t : Edge) (w : Bool → V E) (x : Idx → E) :=
  ∀ i, ∃ f : E, axis t i x=f • w i

lemma span_rows {f g : Bool → E} (u : f≠0)
    (h : ∀ c, ¬∀ j, g j=c*f j) (l : Bool → E) : ∃ a b, ∀ i, l i=a*f i+b*g i := by
  let d := f false*g true-f true*g false
  have v : d≠0 := by
    intro e
    change f false*g true-f true*g false=0 at e
    by_cases b : f false=0
    · have n : f true≠0 := by
        intro k
        exact u (funext fun i => by cases i <;> assumption)
      apply h (g true/f true)
      intro j
      cases j
      · apply mul_left_cancel₀ n
        rw [b,mul_zero,mul_zero]
        rw [b,zero_mul,zero_sub,neg_eq_zero] at e
        exact e
      exact (div_mul_cancel₀ _ n).symm
    apply h (g false/f false)
    intro j
    cases j
    · exact (div_mul_cancel₀ _ b).symm
    apply mul_left_cancel₀ b
    rw [←mul_assoc,mul_div_cancel₀ _ b,mul_comm (g false)]
    exact sub_eq_zero.mp e
  refine ⟨(l false*g true-l true*g false)/d,(f false*l true-f true*l false)/d,?_⟩
  intro i
  apply mul_left_cancel₀ v
  conv_rhs =>
    rw [mul_add,←mul_assoc,←mul_assoc d (_/_),mul_div_cancel₀ _ v,mul_div_cancel₀ _ v]
  cases i <;> unfold d <;> ring

lemma span [CharZero E] (p : Along t w x) (q : Along t w y)
    (r : Along t w z) (u : x≠0) (d : ∀ c : E, y≠c • x) :
    ∃ a b : E, z=a • x+b • y := by
  unfold Along at p q r
  choose f hf using p
  choose g hg using q
  choose l hl using r
  have v : f≠0 := by
    intro e
    apply u
    apply determines t
    intro i
    rw [hf,e,Pi.zero_apply,zero_smul]
  have b : ∀ c, ¬∀ j, g j=c*f j := by
    intro a e
    apply d a
    apply sub_eq_zero.mp
    apply determines t
    intro i
    rw [sub,scale,hg,hf,e,smul_smul,sub_self]
  obtain ⟨a,b,k⟩ := span_rows v b l
  refine ⟨a,b,sub_eq_zero.mp (determines t (fun i => ?_))⟩
  rw [sub,add,scale,scale,hl,hf,hg,k,add_smul,smul_smul,smul_smul,sub_self]

end
end Three.Axial
