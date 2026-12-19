import ConeLines

/-! A rational position denominator cannot occur in a primitive whose
free derivative is Cartesian on the cone.  We minimize the position
degree of the denominator, retaining every prime multiplicity. -/
namespace Three
noncomputable section
open MvPolynomial

lemma Chart.position_raw {R K : Type} [Field R] [Field K] {P : Cover K} (H : Chart R K P)
    (p : Poly R) : C (H.atQ p)∈H.L := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    unfold atQ
    rw [eval₂Hom_C]
    apply H.constant
    rw [←H.base]
    exact ⟨r,rfl⟩
  | add p q hp hq => rw [map_add,map_add];exact H.L.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul]
    apply H.L.mul_mem hp
    unfold atQ
    rw [eval₂Hom_X']
    exact H.pos i

namespace RealPhase.Data
open ConeChart
variable {m : Data}

lemma cancel_fraction {p : m.BasePoly} {d : Poly ℝ} (nd : d≠0)
    (n : ∀ r : Poly ℝ, Prime r → r∣d → ¬m.posC r∣p)
    {y : m.BasePoly} (v : m.posC d∣p*y) : m.posC d∣y := by
  have _i := m.basic_span
  induction d using UniqueFactorizationMonoid.induction_on_prime generalizing y with
  | h₁ => exact (nd rfl).elim
  | h₂ a e => exact (e.map m.posC).dvd
  | h₃ a r nz g ih =>
    rw [map_mul] at v ⊢
    have b : Prime (m.posC r) := m.real_position_prime r g
    obtain ⟨z,rfl⟩ := (b.dvd_or_dvd (dvd_trans (dvd_mul_right _ _) v)).resolve_left
      (n r g (dvd_mul_right _ _))
    rw [mul_left_comm p] at v
    exact mul_dvd_mul_left _ (ih nz (fun t h l => n t h (dvd_mul_of_dvd_right l _))
      ((mul_dvd_mul_iff_left b.ne_zero).mp v))

lemma scaled_fraction {f : Poly K} (r : f∈scaled chart.L) (m : Data) :
    ∃ d : Poly ℝ, d≠0 ∧ ∃ p : m.BasePoly,
      m.tables p=m.tables (m.posC d)*cut m.system.kin f ∧
      ∀ t : Poly ℝ, Prime t → t∣d → ¬m.posC t∣p := by
  classical
  have _i := m.cone_span
  let L (n : ℕ) := ∃ d : Poly ℝ, d≠0 ∧ ∃ p : m.BasePoly,
      m.tables p=m.tables (m.posC d)*cut m.system.kin f ∧ d.totalDegree=n
  have some : ∃ n,L n := by
    obtain ⟨a,na,ha,h⟩ := r
    obtain ⟨d,j⟩ := chart.scalar_of_raw ha
    rw [pos_eval] at j
    have v : cut m.system.kin (C a*f)∈m.tables.range := (m.raw_range _).mpr ⟨_,h,rfl⟩
    obtain ⟨p,e⟩ := v
    exact ⟨_,d,fun u => na (by rw [←j,u,map_zero]),p,by rw [m.tables_pos,j,e,map_mul],rfl⟩
  obtain ⟨d,nd,p,h,hd⟩ := Nat.find_spec some
  refine ⟨d,nd,p,h,?_⟩
  rintro t ht ⟨d',rfl⟩ ⟨p',rfl⟩
  have j : m.tables (m.posC t)≠0 :=
    (map_ne_zero_iff m.tables m.tables_inj).mpr (m.posC_nonzero ht.ne_zero)
  rw [map_mul,map_mul m.posC,map_mul m.tables,mul_assoc] at h
  have le := Nat.find_min' some (show L d'.totalDegree from
    ⟨d',right_ne_zero_of_mul nd,p',mul_left_cancel₀ j h,rfl⟩)
  rw [totalDegree_mul_of_isDomain ht.ne_zero (right_ne_zero_of_mul nd)] at hd
  have p0 := poly_high ht.ne_zero ht.not_isUnit
  omega

theorem cone_primitive {f : Poly K} (r : f∈scaled chart.L)
    (v : cut m.system.kin (m.system.D f)∈m.tables.range) :
    cut m.system.kin f∈m.tables.range := by
  have _i := m.basic_span
  obtain ⟨d,nd,p,h,n⟩ := scaled_fraction r m
  obtain ⟨q,eq⟩ := v
  obtain ⟨Y,l⟩ := m.cone_diff
  have a : m.posC d∣p*streamQ m.basicT (m.posC d) := by
    refine ⟨streamQ m.basicT p-m.posC d*q,?_⟩
    apply m.tables_inj
    rw [map_mul,map_mul,map_sub,map_mul,←m.tables_flow l,←m.tables_flow l,h,eq,prodD l.law,l.agree]
    ring
  have g : streamQ m.basicT (m.posC d)=0 := by
    by_contra bad
    exact (stream_lower _ bad).not_ge
      (totalDegree_le_of_dvd_of_isDomain (cancel_fraction nd n a) bad)
  have u : m.system.D (C (positions d))=0 := by
    apply cone_low (m:=m) (free_coeff m.system.free m.system.dc _).totalDegree_le
    rw [←l.agree,←m.tables_pos,m.tables_flow l,g,map_zero]
  have y := chart.position_raw d
  rw [pos_eval] at y
  have j := chart.constant_raw m.system.free m.system.dc y u
  have c : cut m.system.kin (C (positions d)⁻¹)∈m.tables.range :=
    (m.raw_range _).mpr ⟨_,chart.constant (base_inverse chart j),rfl⟩
  convert m.tables.range.mul_mem c (show m.tables p∈m.tables.range from ⟨p,rfl⟩) using 1
  have w := (map_ne_zero_iff positions pos_inj).mpr nd
  rw [h,m.tables_pos,←mul_assoc,←map_mul,←map_mul,←map_mul C,inv_mul_cancel₀ w,map_one,one_mul]

#print axioms cone_primitive
end RealPhase.Data
end
end Three
