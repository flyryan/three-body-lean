import SpaceRatioFinal

/-! An algebraic extension of the coefficient test at zero. -/
namespace Three.ShapeRoot
noncomputable section
open Three RatioLocal SpacePlace Polynomial RealPhase.Fibre
variable {E K : Type} [Field E] [Field K] {s x y z r w u v a b c d e f t i j k p q h : E}
  {D : E → E} {G : RatioLocal.Clock D s} {V : ValuationSubring E} {α β : Base V}


/-- Radicals with a rational square vanishing at zero can be used regardless of branch.
The logarithmic derivative is required to have a regular rational representation. -/
inductive At (G : Clock D s) : E → E → Prop
| basic {x a : E} (h : at0 G x a) : At G x a
| root {x y b : E} (h : at0 G (x^2) 0) (l : at0 G y b) (u : D x=x*y) : At G x 0
| add {x y a b : E} (f : At G x a) (g : At G y b) : At G (x+y) (a+b)
| sub {x y a b : E} (f : At G x a) (g : At G y b) : At G (x-y) (a-b)
| mul {x y a b : E} (f : At G x a) (g : At G y b) : At G (x*y) (a*b)
| div {x y a b : E} (f : At G x a) (g : At G y b) (n : b≠0) : At G (x/y) (a/b)

lemma At.const (G : Clock D s) (m : D a=0) : At G a a := .basic (.const G m)
lemma At.origin (G : Clock D s) : At G s 0 := .basic (.origin G)
lemma At.nat (G : Clock D s) (n : ℕ) : At G (n:E) (n:E) := .basic (.nat G n)
lemma At.pow (u : At G x a) (n : ℕ) : At G (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero];exact At.const G G.law.one
  | succ n h => rw [pow_succ,pow_succ];exact h.mul u

lemma small_root (h : Read V (x^2) 0) : Read V x 0 := by
  have k : x∈V := by
    rcases V.mem_or_inv_mem x with a|a
    · exact a
    by_cases g:x=0
    · rw [g];exact V.zero_mem
    have t:=V.mul_mem _ _ h.mem a
    rwa [sq,mul_inv_cancel_right₀ g] at t
  obtain ⟨m,f⟩:=Read.choose k
  have p : m=0:=sq_eq_zero_iff.mp ((f.pow 2).unique h)
  exact p ▸ f

lemma exists_origin [CharZero E] (G : Clock D s) : ∃ V,Origin G V := by
  have n:D s≠0:=by rw [G.moves];exact G.nz
  have h:Function.Injective (eval₂RingHom G.law.ker.subtype s):=by
    exact (injective_iff_map_eq_zero _).mpr (fun p i=>free_eval (j:=G.law.ker.subtype)
      Subtype.val_injective G.law (fun v=>v.property) n p i)
  obtain ⟨V,u,k⟩:=SpacePlace.along _ (eval₂RingHom G.law.ker.subtype (0:E)) h
  refine ⟨V,⟨?_,(Read.small V).mpr ?_⟩⟩
  · intro a e
    simpa only [coe_eval₂RingHom,eval₂_C, Subring.subtype_apply] using u (Polynomial.C ⟨a,e⟩)
  simpa only [coe_eval₂RingHom,eval₂_X] using k X (by simp)

end
end Three.ShapeRoot
