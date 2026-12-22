import TurnOrderCompare

/-! At a logarithmic derivative, compare the orders of a source and the differentiated function. -/
namespace Three.TurnOrder
noncomputable section
open ZPlane LogPole LinePole LineValue LineTame TurnShape
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {H D : E → E} {R w b e γ T S h z x y : E} {q m : ℚ}


theorem fork (d : Data P H z) (n : x≠0) (h : Value P (ratio H x) (q:K))
    {a : K} (k : Value P x a) :
    (q=0 ∧ a≠0) ∨ (0<q ∧ a=0) := by
  by_cases b : a=0
  · exact .inr ⟨positive n d h (b ▸ k),b⟩
  have v:=(unit_log d k b)
  exact .inl ⟨by exact_mod_cast h.unique v,b⟩

theorem leading (d : Data P H z) (n : x≠0) (b₀ : b≠0)
    (u : Value P (ratio H x) (q:K)) (l : Value P (ratio H b) (m:K))
    {a : K} (h : Value P (H b/x) a) (n₀ : a≠0) :
    Value P (x/b) ((m:K)/a) ∧ (m=q ∨ m=0 ∧ 0<q) ∧ (m≠0 ∨ 0<q) := by
  have c:=(l.div h n₀)
  have j : H b≠0:=left_ne_zero_of_mul (b:=x⁻¹) (by rw [←div_eq_mul_inv];exact h.ne n₀)
  have w : ratio H b/(H b/x)=x/b := by rw [ratio];field_simp
  rw [w] at c
  have v:=compare d.law n b₀ u l
  rw [←Rat.cast_sub] at v
  refine ⟨c,?_⟩
  rcases fork d (div_ne_zero n b₀) v c with h₁|h₁
  · refine ⟨.inl (sub_eq_zero.mp h₁.1).symm,.inl ?_⟩
    intro t
    apply h₁.2
    rw [t,Rat.cast_zero,zero_div]
  have m₀ : m=0 := by
    exact_mod_cast (div_eq_zero_iff.mp h₁.2).resolve_right n₀
  have r : 0<q:=by simpa only [m₀,sub_zero] using h₁.1
  exact ⟨.inr ⟨m₀,r⟩,.inr r⟩

end
end Three.TurnOrder
