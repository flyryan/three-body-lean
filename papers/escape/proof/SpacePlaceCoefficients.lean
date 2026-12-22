import SpacePlaceRead

/-! Rational coefficients regular at zero have the expected residues. -/
namespace Three.SpacePlace
noncomputable section
open Three RatioLocal Polynomial LineChart LinePolynomial ZPlane
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E}
  {x₀ y₀ z₀ : IsLocalRing.ResidueField V}


lemma Read.pow (h : Read V x x₀) (n : ℕ) : Read V (x^n) (x₀^n) := by
  obtain ⟨b,rfl,rfl⟩:=h
  exact ⟨b^n,rfl,map_pow _ _ n⟩

lemma Read.neg (h : Read V x x₀) : Read V (-x) (-x₀) := by
  obtain ⟨b,rfl,rfl⟩:=h
  exact ⟨-b,rfl,map_neg _ _⟩

lemma Read.nat (V : ValuationSubring E) (n : ℕ) : Read V (n:E) (n:Base V) := by
  induction n with
  | zero => simpa using Read.nil V
  | succ n j => simpa only [Nat.cast_succ] using j.add (Read.one V)

structure Origin (G : Clock D s) (V : ValuationSubring E) : Prop where
  base : ∀ a : E, D a=0 → a∈V
  small : Read V s 0

lemma Origin.poly (o : Origin G V) (h : regular G x a) :
    D a=0 ∧ ∃ u, Read V x u ∧ Read V a u := by
  obtain ⟨p,rfl,rfl⟩:=h
  induction p using Polynomial.induction_on' with
  | add p q h l =>
    obtain ⟨i,u,w,y⟩:=h
    obtain ⟨j,v,d,z⟩:=l
    rw [eval₂_add,eval₂_add,G.law.add,i,j,zero_add]
    exact ⟨rfl,_,w.add d,y.add z⟩
  | monomial n b =>
    rw [eval₂_monomial,eval₂_monomial]
    have i : D (G.law.ker.subtype b)=0:=b.property
    obtain ⟨v,k⟩:=Read.choose (o.base _ i)
    refine ⟨?_,_,k.mul (o.small.pow n),k.mul ((Read.nil V).pow n)⟩
    cases n with
    | zero => rw [pow_zero,mul_one,i]
    | succ n => rw [zero_pow (Nat.succ_ne_zero _),mul_zero,G.law.zero]

lemma Origin.rational (o : Origin G V) (h : at0 G x a) (z : Read V a x₀) :
    Read V x x₀ := by
  obtain ⟨q,b,t,n,k⟩:=h
  obtain ⟨d,v,u,w⟩:=o.poly t
  obtain ⟨_,_,i,l⟩:=o.poly k
  have r : v≠0:=by
    intro c
    rw [c,Read.small,ValuationSubring.mem_nonunits_iff_or] at w
    exact (w.resolve_left n) (o.base _ (Umbilic.killInv G.law d))
  rw [l.unique (z.mul w)] at i
  have p:=i.mul (u.inv r)
  have b₁:=u.vanish
  rwa [mul_inv_cancel_right₀ (fun f=>r (b₁ f)),mul_inv_cancel_right₀ r] at p

end
end Three.SpacePlace
