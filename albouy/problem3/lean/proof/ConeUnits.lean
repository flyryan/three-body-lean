import RealFactors

/-! Units and unique factorization on the kinetic cone. -/
namespace Three
noncomputable section
open MvPolynomial

variable {E : Type} [Field E] {T : Poly E}

lemma cone_unit (h : Hom 2 T) (t : Prime T)
    {a : hypersurface T} (v : IsUnit a) : ∃ c : E, cut T (C c)=a := by
  have _i : (Ideal.span {T}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  obtain ⟨w,rfl⟩ := cut_onto T a
  obtain ⟨p,pe,m⟩ := least_lift T w
  obtain ⟨u,eu⟩ := (isUnit_iff_exists_inv.mp v)
  obtain ⟨q,rfl⟩ := cut_onto T u
  have x : T∣p*q-C 1 := cut_zero.mp (by rw [map_sub,map_mul,pe,eu,map_one,map_one,sub_self])
  have z : p.totalDegree=0 := by
    by_contra k
    have n := Nat.pos_of_ne_zero k
    apply m.top (by rw [hom_deg h t.ne_zero];decide) (poly_nz n)
    rw [hom_head h t.ne_zero]
    exact unit_head h t n one_ne_zero x
  exact ⟨p.coeff 0,by rw [←totalDegree_eq_zero_iff_eq_C.mp z,pe]⟩

lemma scalar_cone (h : Hom 2 T) (t : Prime T) : PlusI.ScalarUnits (hypersurface T) := by
  intro u v d
  obtain ⟨a,rfl⟩ := cone_unit h t v
  have w : 1+cut T (C a)=cut T (C (1+a)) := by rw [map_add,map_one,map_add,map_one]
  rw [w] at d ⊢
  have nz : 1+a≠0 := by
    intro e
    rw [e,map_zero,map_zero] at d
    exact d rfl
  exact ((isUnit_iff_ne_zero.mpr nz).map C).map (cut T)

lemma PlusI.ScalarUnits.transfer {R S : Type} [CommRing R] [CommRing S]
    (h : PlusI.ScalarUnits R) (e : R ≃+* S) : PlusI.ScalarUnits S := by
  intro u t k
  have z : 1+e.symm u≠0 := by
    rw [←map_one e.symm,←map_add]
    exact (map_ne_zero_iff e.symm e.symm.injective).mpr k
  simpa using (h _ (t.map e.symm) z).map e

namespace RealPhase.Data
local instance : Fact (∀ r : K, r^2≠ -1+0*r) :=
  ⟨fun r => by rw [zero_mul,add_zero];exact no_i r⟩
variable (m : Data)

lemma cone_prime : Prime m.system.kin := m.regular_forms.t_prime
lemma cone_hom : Hom 2 m.system.kin := m.regular_forms.kinetic
lemma cone_span : (Ideal.span {m.system.kin}).IsPrime :=
  (Ideal.span_singleton_prime m.cone_prime.ne_zero).mpr m.cone_prime

theorem cone_factorial : UniqueFactorizationMonoid (Three.hypersurface m.system.kin) := by
  have _i := m.cone_span
  have c : UniqueFactorizationMonoid (PlusI (Three.hypersurface m.system.kin)) := by
    have v := m.complex_ufd 0 0
    have k : surface m.system.kin m.square 0 0=m.system.kin := by
      rw [surface,divisorForm,ite_eq_left rfl,map_zero,sub_zero,mul_one,sub_zero]
    rwa [k] at v
  have w := m.generic_regular (PlusI.inc K)
  apply PlusI.descend_factorial c
    ((scalar_cone w.kinetic w.t_prime).transfer (PlusI.splitEquiv m.system.kin))
  have y := (isUnit_iff_ne_zero.mpr (two_ne_zero (α:=K))).map ((cut m.system.kin).comp C)
  rwa [map_ofNat] at y

#print axioms cone_factorial
end RealPhase.Data
end
end Three
