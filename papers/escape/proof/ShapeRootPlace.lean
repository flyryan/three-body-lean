import ShapeRootData

/-! Every permitted operation preserves the residue at a zero of the clock. -/
namespace Three.ShapeRoot
noncomputable section
open Three RatioLocal SpacePlace Polynomial RealPhase.Fibre
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {α β : Base V}



lemma polynomial_fixed (m : regular G x a) : D a=0 := by
  obtain ⟨p,_,rfl⟩:=m
  rw [eval_diff G.law (fun v=>v.property),G.law.zero,mul_zero]

lemma At.fixed (h : At G x a) : D a=0 := by
  induction h with
  | basic t =>
    obtain ⟨q,b,u,n,k⟩:=t
    have m:=polynomial_fixed k
    rw [prodD G.law,polynomial_fixed u,mul_zero,add_zero] at m
    exact (mul_eq_zero.mp m).resolve_right n
  | root => exact G.law.zero
  | add _ _ h l => rw [G.law.add,h,l,add_zero]
  | sub _ _ h l => rw [G.law.sub,h,l,sub_zero]
  | mul _ _ h l => rw [prodD G.law,h,l,mul_zero,zero_mul,add_zero]
  | div _ _ _ h l => exact Umbilic.killDiv G.law h l

lemma At.read (h : At G x a) (o : Origin G V) : ∃ z,Read V x z ∧ Read V a z := by
  induction h with
  | basic t =>
    obtain ⟨c,w⟩:=Read.choose (o.base _ (At.basic t).fixed)
    exact ⟨c,o.rational t w,w⟩
  | root m _ _ => exact ⟨0,small_root (o.rational m (Read.nil V)),Read.nil V⟩
  | add _ _ h j =>
    obtain ⟨_,u,v⟩:=h
    obtain ⟨_,w,t⟩:=j
    exact ⟨_,u.add w,v.add t⟩
  | sub _ _ h j =>
    obtain ⟨_,u,v⟩:=h
    obtain ⟨_,w,t⟩:=j
    exact ⟨_,u.sub w,v.sub t⟩
  | mul _ _ h j =>
    obtain ⟨_,u,v⟩:=h
    obtain ⟨_,w,t⟩:=j
    exact ⟨_,u.mul w,v.mul t⟩
  | div _ r n h j =>
    obtain ⟨_,u,v⟩:=h
    obtain ⟨d,w,t⟩:=j
    have e:d≠0:=by
      intro he
      rw [he,Read.small,ValuationSubring.mem_nonunits_iff_or] at t
      exact (t.resolve_left n) (o.base _ (Umbilic.killInv G.law r.fixed))
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact ⟨_,u.mul (w.inv e),v.mul (t.inv e)⟩

lemma At.atPlace (h : At G x a) (o : Origin G V) (p : Read V a α) : Read V x α := by
  obtain ⟨_,u,v⟩:=h.read o
  exact v.unique p ▸ u

lemma At.ne [CharZero E] (h : At G x a) (n : a≠0) : x≠0 := by
  obtain ⟨V,o⟩:=exists_origin G
  obtain ⟨_,u,r⟩:=h.read o
  intro e
  rw [u.vanish e,Read.small,ValuationSubring.mem_nonunits_iff_or] at r
  exact (r.resolve_left n) (o.base _ (Umbilic.killInv G.law h.fixed))

end
end Three.ShapeRoot
