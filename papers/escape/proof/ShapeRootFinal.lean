import ShapeRootPlace

/-! Euler differentiation and transport to an extension preserve the enlarged chart. -/
namespace Three.ShapeRoot
noncomputable section
open Three RatioLocal SpacePlace Polynomial RealPhase.Fibre
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {α β : Base V}


lemma At.diff [CharZero E] (h : At G x a) : At G (D x) 0 := by
  induction h with
  | basic i => exact .basic i.diff
  | root i l u =>
    rw [u]
    simpa only [zero_mul] using (At.root i l u).mul (.basic l)
  | add _ _ g h =>
    rw [G.law.add]
    simpa only [add_zero] using g.add h
  | sub _ _ g h =>
    rw [G.law.sub]
    simpa only [sub_zero] using g.sub h
  | mul f g i l =>
    rw [prodD G.law]
    simpa only [zero_mul,mul_zero,add_zero] using (i.mul g).add (f.mul l)
  | @div x y a b f g n i l =>
    have t:=g.ne n
    have w:D (x/y)=(D x-(x/y)*D y)/y:=by
      rw [eq_div_iff t,eq_sub_iff_add_eq,←prodD G.law,div_mul_cancel₀ _ t]
    rw [w]
    simpa only [mul_zero,sub_zero,zero_div] using (i.sub ((f.div g n).mul l)).div g n

lemma At.image [CharZero K] {ι : E →+* K} {U : K → K} (h : At G x a)
    (g : Clock U (ι s)) (d : ∀ x,ι (D x)=U (ι x)) : At g (ι x) (ι a) := by
  induction h with
  | basic i => exact .basic (SpaceMap.rational g d i)
  | root i l u =>
    rw [map_zero]
    have p:=SpaceMap.rational g d i
    rw [map_pow,map_zero] at p
    exact .root p (SpaceMap.rational g d l) (by rw [←d,u,map_mul])
  | add _ _ f t => rw [map_add,map_add]; exact f.add t
  | sub _ _ f t => rw [map_sub,map_sub]; exact f.sub t
  | mul _ _ f t => rw [map_mul,map_mul]; exact f.mul t
  | div _ _ n f t => rw [map_div₀,map_div₀]; exact f.div t ((map_ne_zero ι).mpr n)

end
end Three.ShapeRoot
