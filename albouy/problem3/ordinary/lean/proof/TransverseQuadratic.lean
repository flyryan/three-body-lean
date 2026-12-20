import TransverseSpan

/-! Even after excluding any finite list of slopes, the motion of a prime is detected. -/
namespace Three.Transverse
noncomputable section
open ZPlane ZPlane.Body
variable {K k : Type*} [Field K] [Field k] [CharZero K] {ι : k →+* K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {D A B F : K → K}
    {x r y d z u : K}


open Polynomial

lemma interpolate {G : K[X]} (w : G≠0)
    (h : ∀ z∈ι.range, G.eval z≠0 → x+z*r+z^2*y=0) :
    x=0 ∧ r=0 ∧ y=0 := by
  let q := C x+X*C r+X^2*C y
  have t : G*q=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective (fun a b s => Nat.cast_injective (R:=K) s :
      Function.Injective (fun a : ℕ => (a:K)))).mono
    rintro _ ⟨n,rfl⟩
    change (G*q).eval (n:K)=0
    rw [eval_mul]
    by_cases e : G.eval (n:K)=0
    · rw [e,zero_mul]
    · refine mul_eq_zero.mpr (Or.inr ?_)
      simpa only [q,eval_add,eval_mul,eval_X,eval_pow,eval_C] using
        h _ ⟨n,map_natCast ι n⟩ e
  have v (a : K) : x+a*r+a^2*y=0 := by
    have m := congrArg (eval a) ((mul_eq_zero.mp t).resolve_left w)
    simpa only [q,eval_add,eval_mul,eval_X,eval_pow,eval_C,eval_zero] using m
  have e := v 0
  have b := v 1
  have c := v (-1)
  constructor
  · simpa using e
  constructor
  · linear_combination b/2 - c/2
  · linear_combination b/2 + c/2 - e

lemma found (M : P.Model ι.range) (h : Prime p) {G : K[X]} (w : G≠0) :
    ∃ z∈ι.range, G.eval z≠0 ∧ ∃ D, P.Ray z D ∧ (∀ v∈ι.range, D v=0) ∧
      D (P.table ι p)≠0 := by
  obtain ⟨A,B,F,f⟩ := frame M
  by_contra! n
  apply (show ∀ a : A (P.table ι p)=0 ∧ B (P.table ι p)=0 ∧ F (P.table ι p)=0,
    False from fun a => move M f h a.1 a.2.1 a.2.2)
  apply interpolate (ι:=ι) w
  intro z vz vz'
  have e := (f.low.plus (f.mid.scale z)).plus (f.high.scale (z^2))
  apply n z vz vz' _ _ e.kill
  refine ⟨⟨e.law,fun i => e.kill _ (M.a i),fun i => e.kill _ (M.b i),?_,?_,?_,?_⟩,
    e.kill _ vz⟩
  · exact e.dx.trans (by unfold t;ring)
  · exact e.dr.trans (by unfold t;ring)
  · exact e.dy.trans (by unfold s;ring)
  · exact e.dd.trans (by unfold s;ring)

end
end Three.Transverse
