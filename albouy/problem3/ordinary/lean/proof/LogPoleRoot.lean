import LogPoleAbsolute

/-! Quadratic extensions as explicit Noetherian subrings of the large field. -/
namespace Three.LogPole
noncomputable section
open ZPlane ZPlane.Body
variable {E : Type*} [Field E] {D : E → E} {S T : Subring E}
  {u v x y f a b c z t : E}
open SquareClasses


def Separate (S : Subring E) (t : E) : Prop :=
  ∀ a∈S, ∀ b∈S, a+b*t=0 → b=0

lemma Separate.coeff (r : Separate S t) (i : a∈S) (j : b∈S) (k : c∈S) (l : x∈S)
    (h : a+b*t=c+x*t) : a=c ∧ b=x := by
  have b₀ := sub_eq_zero.mp (r _ (S.sub_mem i k) _ (S.sub_mem j l) (by linear_combination h))
  rw [b₀] at h
  exact ⟨add_right_cancel h,b₀⟩

lemma adjoined (p : t*t∈S) : t∈root S t p :=
  ⟨0,S.zero_mem,1,S.one_mem,by ring⟩

lemma root_noetherian [IsNoetherianRing S] (p : t*t∈S) :
    IsNoetherianRing (root S t p) := by
  let g : S →+* root S t p := S.subtype.codRestrict _ (fun x => old_mem p x.property)
  let y : root S t p := ⟨t,adjoined p⟩
  apply isNoetherianRing_of_surjective _ _ (Polynomial.eval₂RingHom g y)
  rintro ⟨_,a,i,b,j,rfl⟩
  refine ⟨Polynomial.C ⟨a,i⟩+Polynomial.C ⟨b,j⟩*Polynomial.X,?_⟩
  rw [map_add,map_mul,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_C,
    Polynomial.eval₂_X]
  rfl

lemma reduce_square (r : ∀ x∈S, Multiple S u (x*x) → Multiple S u x) :
    Reduced S u := by
  intro x h n
  induction n with
  | zero =>
    rintro ⟨q,v,k⟩
    exact ⟨q*x,S.mul_mem v h,by rw [←mul_assoc,←k,pow_zero,one_mul]⟩
  | succ n ih =>
    rintro ⟨q,v,k⟩
    cases n with
    | zero => exact ⟨_,v,by rwa [pow_one] at k⟩
    | succ n =>
      apply ih
      apply r _ (S.pow_mem h _)
      exact ⟨q*x^n,S.mul_mem v (S.pow_mem h n),by
        rw [←mul_assoc,←k,←pow_add,←pow_add]
        congr 1
        omega⟩

end
end Three.LogPole
