import ConeRational

/-! Free motion on T=0. After the signs have descended and position
denominators have been removed, the strictly decreasing position
degree rules out a nonzero cofactor. -/
namespace Three
noncomputable section
open MvPolynomial

lemma Law.stable_unit {A : Type} [CommRing A] {D : A → A} (d : Law D)
    {p u : A} (h : p∣D p) (v : IsUnit u) : u*p∣D (u*p) := by
  apply dvd_trans (show u*p∣p by simpa using mul_dvd_mul (show u∣1 from v.dvd) (dvd_refl p))
  rw [prodD d]
  exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right h _)

namespace RealPhase.Data
variable {m : Data} {p : Poly K}

theorem cone_free (n : ¬m.system.kin∣p)
    (t : cut m.system.kin p∣cut m.system.kin (m.system.D p)) :
    ∃ a : K, a≠0 ∧ cut m.system.kin (C a*p)∈m.tables.range ∧
      cut m.system.kin (m.system.D (C a*p))=0 := by
  have _i := m.basic_span
  have _j := m.cone_span
  have e : cut m.system.kin p≠0 := fun v => n (cut_zero.mp v)
  obtain ⟨b,k,q,h,g⟩ := System.cone_clearing m.cone_prime m.cone_factorial m.kinetic_solves e t
  have y : m.coeffCone b*cut m.system.kin p∈m.tables.range := by
    apply (m.raw_range _).mpr
    exact ⟨q,h,by rw [←g,map_mul];rfl⟩
  obtain ⟨a,na,r,z,j⟩ := m.primitive_scale e ⟨_,k,y⟩
  have u : cut m.system.kin (C a*p)=m.tables r := by rw [map_mul,z];rfl
  obtain ⟨Y,l⟩ := m.cone_diff
  refine ⟨a,na,⟨_,u.symm⟩,?_⟩
  have w : cut m.system.kin p∣Y (cut m.system.kin p) := by rw [l.agree];exact t
  have f : m.tables r∣m.tables (ConeChart.streamQ m.basicT r) := by
    rw [←m.tables_flow l,z]
    exact l.law.stable_unit w ((isUnit_iff_ne_zero.mpr na).map m.coeffCone)
  have nz : m.tables r≠0 := by rw [z];exact mul_ne_zero (m.cc_nz na) e
  have d := m.divide_raw nz j f
  have zero : ConeChart.streamQ m.basicT r=0 := by
    by_contra v
    exact (ConeChart.stream_lower m.basicT v).not_ge (totalDegree_le_of_dvd_of_isDomain d v)
  rw [←l.agree,u,m.tables_flow l,zero,map_zero]

lemma cone_low {f : Poly K} (k : f.totalDegree≤1) (h : cut m.system.kin f=0) : f=0 := by
  by_contra z
  have y := totalDegree_le_of_dvd_of_isDomain (cut_zero.mp h) z
  rw [hom_deg m.cone_hom m.cone_prime.ne_zero] at y
  omega

theorem cone_linear {b : Poly K} (n : ¬m.system.kin∣p) (w : Hom 1 b)
    (h : m.system.kin∣m.system.D p-b*p) :
    ∃ a : K, a≠0 ∧ m.system.D (C a)= -(C a*b) := by
  have _i := m.cone_span
  have d := cut_zero.mpr h
  rw [map_sub,sub_eq_zero,map_mul] at d
  obtain ⟨a,u,_,z⟩ := cone_free n (by rw [d];exact dvd_mul_left _ _)
  refine ⟨a,u,eq_neg_of_add_eq_zero_left ?_⟩
  apply cone_low (m:=m)
  · exact ((free_coeff m.system.free m.system.dc a).add (w.C_mul a)).totalDegree_le
  apply mul_right_cancel₀ (show cut m.system.kin p≠0 from fun q => n (cut_zero.mp q))
  rw [prodD m.system.law,map_add,map_mul,map_mul _ (C a),d] at z
  rw [map_add,map_mul,add_mul,mul_assoc,zero_mul,z]

#print axioms cone_free
#print axioms cone_linear
end RealPhase.Data
end
end Three
