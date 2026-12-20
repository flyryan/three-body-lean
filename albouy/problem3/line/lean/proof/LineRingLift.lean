import LineRingSplit

/-! Lift all residue values first along integral equations and then through local quotients. -/
namespace Three.LineRing
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E} {x y z : E}


open LineTame

theorem reduce_eq [Algebra K[X] E] (c : P.i=(algebraMap K[X] E).comp C)
    (v : Value P (algebraMap K[X] E X) 0) (m : x∈P.S) (p : K[X][X]) :
    Value P (p.eval₂ (algebraMap K[X] E) x -
      (p.map (evalRingHom 0)).eval₂ P.i x) 0 := by
  rw [eval₂_map]
  induction p using Polynomial.induction_on with
  | C a =>
    rw [eval₂_C,eval₂_C]
    exact Value.small.mpr (poly _ c v a)
  | add p q hp hq =>
    rw [eval₂_add,eval₂_add,add_sub_add_comm]
    simpa only [add_zero] using hp.add hq
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,eval₂_mul (algebraMap K[X] E),eval₂_mul (P.i.comp (evalRingHom 0)),eval₂_X,eval₂_X,←sub_mul]
    exact small_product ih m

theorem Place.full [Algebra K[X] E] [IsAlgClosed K] (u : Place (integralClosure K[X] E) P)
    (c : P.i=(algebraMap K[X] E).comp C) (v : Value P (algebraMap K[X] E X) 0) :
    Full P := by
  let A := integralClosure K[X] E
  have w : ∀ a : A, ∃ k, Value P (algebraMap A E a) k := by
    intro a
    obtain ⟨p,t,e⟩ := a.property
    have h := reduce_eq c v (u.keep a) p
    change p.eval₂ (algebraMap K[X] E) (algebraMap A E a) = 0 at e
    rw [e,zero_sub] at h
    apply monic_value (u.keep a) _ (t.map (evalRingHom 0))
    simpa only [neg_neg,neg_zero] using h.neg
  intro x k
  obtain ⟨a,b,n,t,e⟩ := u.fraction x k
  obtain ⟨r,g⟩ := w a
  obtain ⟨s,h⟩ := w b
  have b₀ : s ≠ 0 := fun d => inverse_unit (d ▸ h) n t
  exact ⟨r/s,((eq_div_iff n).mpr e).symm ▸ g.div h b₀⟩

end
end Three.LineRing
