import LineRingAbove

/-! Reduction of a monic equation over algebraically closed constants. -/
namespace Three.LineRing
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E} {x y z : E}


theorem monic_value [IsAlgClosed K] (m : x∈P.S) (p : K[X]) (hp : p.Monic)
    (u : Value P (p.eval₂ P.i x) 0) : ∃ a, Value P x a := by
  by_contra! k
  have step : ∀ l : Multiset K,
      let w := (l.map fun a => X-C a).prod.eval₂ P.i x
      w ≠ 0 ∧ w⁻¹∈P.S := by
    intro l
    induction l using Multiset.induction_on with
    | empty => simp
    | @cons a l ih =>
      have t : ¬ Multiple P.S P.u (x-P.i a) := k a
      have n : x-P.i a ≠ 0 := fun e => t (e.symm ▸ small_zero P)
      have g := (P.loc.decide (P.S.sub_mem m (P.constant a))).resolve_right t
      simp only [Multiset.map_cons,Multiset.prod_cons,eval₂_mul,eval₂_sub,
        eval₂_X,eval₂_C,mul_inv]
      exact ⟨mul_ne_zero n ih.1,P.S.mul_mem g ih.2⟩
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp] at u
  exact LineTame.inverse_unit u (step _).1 (step _).2

theorem poly (j : K[X] →+* E) (c : P.i=j.comp C)
    {t : K} (v : Value P (j X) t) (p : K[X]) : Value P (j p) (p.eval t) := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [eval_C]
    simpa only [c,RingHom.comp_apply] using P.const a
  | add p q hp hq => rw [map_add,eval_add]; exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,map_mul,eval_mul,eval_X]
    exact ih.mul v

end
end Three.LineRing
