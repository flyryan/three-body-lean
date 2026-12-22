import LineRingBound

/-! Every finite extension of the parameter field has a tame logarithmic place above zero. -/
namespace Three.LineRing
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E} {x y z : E} {H : E → E}
  {A : Type*} [CommRing A] [Algebra A E]


theorem Place.extend (u : Place A P) (d : Law H) (m : ℕ)
    (j : ∀ a : A, P.u^m * H (algebraMap A E a) ∈ P.S) :
    ∀ x∈P.S, P.u^m * H x ∈ P.S := by
  intro x h
  obtain ⟨a,b,n,r,e⟩ := u.fraction x h
  have k := P.S.mul_mem (P.S.sub_mem (j a) (P.S.mul_mem h (j b))) r
  rw [←e,prodD d,mul_add,mul_left_comm (P.u^m) x,add_sub_cancel_right,
    ←mul_assoc,mul_inv_cancel_right₀ n] at k
  exact k

theorem exists_data (K E : Type*) [Field K] [Field E] [IsAlgClosed K]
    [Algebra K[X] E] (R : Type*) [Field R] [CharZero R] [Algebra K[X] R]
    [IsFractionRing K[X] R] [Algebra R E] [IsScalarTower K[X] R E] [FiniteDimensional R E]
    {H : E → E} (d : Law H) (k : ∀ a : K, H (algebraMap K[X] E (C a))=0)
    (t : H (algebraMap K[X] E X)=algebraMap K[X] E X) :
    ∃ P : LineValue.Point K E, P.i=(algebraMap K[X] E).comp C ∧
      LineTame.Data P H (algebraMap K[X] E X) := by
  obtain ⟨hm,P,c,v,u⟩ := finite_cover K E R
  have n : algebraMap K[X] E X ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply K[X] R E]
    exact (map_ne_zero_iff _ (algebraMap R E).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective K[X] R)).mpr X_ne_zero)
  have g : ∀ a, H (P.i a)=0 := by rw [c];exact k
  obtain ⟨m,w⟩ := denominator u d (poly_stable d _ c g v t)
  exact ⟨P,c,d,v,n,t,g,u.full c v,m,u.extend d m w⟩

end
end Three.LineRing
