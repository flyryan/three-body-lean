import RightNearFinal

/-! Parametrize the conic at either sign of its vertical intercept. -/
namespace Three.RightSheet
noncomputable section
open Three RatioLocal RightNear
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {H : E → E} {α β γ δ θ σ η ρ : E} {A B C J L R S T U W Z : E} {n o : E}


structure Chart (G : Clock D s) (H : E → E) (t Z : E) : Prop where
  log : Clock H t
  unit : Z≠0
  shift : ∀ x,D x=Z*H x
  rel : Z^2=1+t^2
  param : s=t/(1+Z)
  ratio : t=2*s/(1-s^2)
  hyp : Z=(1+s^2)/(1-s^2)

lemma rational [CharZero E] (t₀ : t≠0) (q : Z^2=1+t^2) :
    1+Z≠0 ∧ 1-(t/(1+Z))^2≠0 ∧
      t=2*(t/(1+Z))/(1-(t/(1+Z))^2) ∧
      Z=(1+(t/(1+Z))^2)/(1-(t/(1+Z))^2) := by
  have p : 1+Z≠0:=by
    intro k
    apply pow_ne_zero 2 t₀
    linear_combination (Z-1)*k-q
  have d : 1-(t/(1+Z))^2=2/(1+Z):=by
    field_simp
    linear_combination q
  rw [d]
  refine ⟨p,div_ne_zero (by norm_num) p,?_,?_⟩
  · field_simp
  field_simp
  linear_combination q

theorem sheet [CharZero E] (g : Clock H t) (z₀ : Z≠0) (q : Z^2=1+t^2) :
    ∃ G : Clock (fun y=>Z*H y) (t/(1+Z)),Chart G H t Z := by
  obtain ⟨p,_,a,b⟩:=rational g.nz q
  have h:=g.law
  have i:=congrArg H q
  rw [pow_two,h.add,pow_two,prodD h,prodD h,h.one,g.moves] at i
  have m : (fun y=>Z*H y) (t/(1+Z))=t/(1+Z):=by
    change Z*H (t/(1+Z))=_
    rw [div_eq_mul_inv,prodD h,LineResidue.inv h p,h.add,h.one,g.moves]
    field_simp
    linear_combination -(t/2)*i+t*q
  exact ⟨⟨h.scale Z,m,div_ne_zero g.nz p⟩,g,z₀,fun _=>rfl,q,rfl,a,b⟩

end
end Three.RightSheet
