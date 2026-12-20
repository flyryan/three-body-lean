import LineRingLift

/-! One common power clears the derivatives of all elements of the finite model. -/
namespace Three.LineRing
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue
variable {K E : Type*} [Field K] [Field E] {P : LineValue.Point K E} {x y z : E} {H : E → E}
  {A : Type*} [CommRing A] [Algebra A E]


theorem poly_stable (d : Law H) (j : K[X] →+* E) (c : P.i=j.comp C)
    (k : ∀ a, H (P.i a)=0) (v : Value P (j X) 0) (t : H (j X)=j X)
    (p : K[X]) : H (j p) ∈ P.S := by
  induction p using Polynomial.induction_on with
  | C a =>
    have g : H (j (C a))=0 := by simpa only [c,RingHom.comp_apply] using k a
    rw [g]
    exact P.S.zero_mem
  | add p q hp hq => rw [map_add,d.add];exact P.S.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,map_mul,prodD d,t]
    exact P.S.add_mem (P.S.mul_mem ih v.reg) (P.S.mul_mem (poly j c v _).reg v.reg)

theorem denominator (u : Place A P) [Algebra K[X] A] [Algebra K[X] E]
    [IsScalarTower K[X] A E] [Module.Finite K[X] A] (d : Law H)
    (stable : ∀ p : K[X], H (algebraMap K[X] E p) ∈ P.S) :
    ∃ m : ℕ, ∀ a : A, P.u^m * H (algebraMap A E a) ∈ P.S := by
  obtain ⟨n,f,e⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (show (⊤ : Submodule K[X] A).FG from Module.Finite.fg_top)
  choose r w using fun i => P.loc.clear (H (algebraMap A E (f i)))
  let m := Finset.univ.sup r
  let B : Submodule K[X] A :=
    { carrier := {a | P.u^m * H (algebraMap A E a) ∈ P.S}
      zero_mem' := by
        have t : H 0 = 0 := by simpa using (d.add 0 0).symm
        simp [t]
      add_mem' := fun {a b} i j => by
        change P.u^m * H (algebraMap A E (a+b)) ∈ P.S
        rw [map_add,d.add,mul_add];exact P.S.add_mem i j
      smul_mem' := fun p a i => by
        change P.u^m * H (algebraMap A E (p • a)) ∈ P.S
        rw [Algebra.smul_def,map_mul,←IsScalarTower.algebraMap_apply,prodD d,mul_add,
          mul_left_comm (P.u^m) (algebraMap K[X] E p)]
        refine P.S.add_mem (P.S.mul_mem (P.S.pow_mem P.loc.reg _) (P.S.mul_mem (stable _) (u.keep a)))
          (P.S.mul_mem ?_ i)
        rw [IsScalarTower.algebraMap_apply K[X] A E]
        exact u.keep _ }
  have t : (⊤ : Submodule K[X] A) ≤ B := by
    rw [←e,Submodule.span_le,Set.range_subset_iff]
    intro i
    have h : r i ≤ m := Finset.le_sup (f:=r) (Finset.mem_univ _)
    obtain ⟨l,g⟩ := Nat.exists_eq_add_of_le h
    change P.u^m * H (algebraMap A E (f i)) ∈ P.S
    rw [g,add_comm,pow_add,mul_assoc]
    exact P.S.mul_mem (P.S.pow_mem P.loc.reg _) (w i)
  exact ⟨m,fun a => t (show a ∈ (⊤ : Submodule K[X] A) from Submodule.mem_top)⟩

end
end Three.LineRing
