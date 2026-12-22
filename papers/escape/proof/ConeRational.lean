import ConeStream

/-! Sign invariance controls position denominators. A representative
of least position degree has no common position-only factor. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable (m : Data)

def coeffCone : K →+* m.ConeRing := (cut m.system.kin).comp C

lemma cc_nz {a : K} (u : a≠0) : m.coeffCone a≠0 := by
  have _i := m.cone_span
  exact (map_ne_zero_iff _ m.coeffCone.injective).mpr u

lemma table_fixed (x : m.BasePoly) {σ : K →+* K} (s : Fixes cover σ) :
    cutEndo (m.system.kinetic_rigid σ s) (m.tables x)=m.tables x := by
  obtain ⟨q,h,e⟩ := (m.raw_range _).mp (show m.tables x∈m.tables.range from ⟨_,rfl⟩)
  rw [←e,cutEndo_at,chart.rigid h σ s]

lemma clear_ratio {x y : m.BasePoly} {z : m.ConeRing}
    (nz : m.tables x≠0) (h : m.tables y=m.tables x*z) :
    ∃ d : Poly ℝ, d≠0 ∧ ∃ p : m.BasePoly, m.tables p=m.tables (m.posC d)*z := by
  have _i := m.cone_span
  obtain ⟨q,rfl⟩ := cut_onto m.system.kin z
  have rigid (σ) (s : Fixes cover σ) :
      cut m.system.kin (MvPolynomial.map σ q)=cut m.system.kin q := by
    have e := congrArg (cutEndo (m.system.kinetic_rigid σ s)) h
    rw [m.table_fixed _ s,map_mul,m.table_fixed _ s,cutEndo_at,h] at e
    exact mul_left_cancel₀ nz e.symm
  obtain ⟨a,na,ca,r,hr,e⟩ := System.cone_rational (M:=m.system) m.kinetic_solves rigid
  obtain ⟨d,h⟩ := chart.scalar_of_raw ca
  rw [pos_eval] at h
  obtain ⟨p,u⟩ := (m.raw_range _).mpr (show ∃ r'∈chart.L,
      cut m.system.kin r'=cut m.system.kin r from ⟨r,hr,rfl⟩)
  exact ⟨d,fun t => na (by rw [←h,t,map_zero]),p,by rw [u,m.tables_pos,h,←e,map_mul]⟩

lemma primitive_scale {x : m.ConeRing} (n : x≠0)
    (u : ∃ a : K, a≠0 ∧ m.coeffCone a*x∈m.tables.range) :
    ∃ a : K, a≠0 ∧ ∃ p : m.BasePoly, m.tables p=m.coeffCone a*x ∧ ConeChart.Avoids p := by
  classical
  have _i := m.basic_span
  have _j := m.cone_span
  let L (s : ℕ) := ∃ a : K, a≠0 ∧ ∃ p : m.BasePoly, m.tables p=m.coeffCone a*x ∧ p.totalDegree=s
  have l : ∃ s, L s := by
    obtain ⟨a,na,p,e⟩ := u
    exact ⟨_,a,na,p,e,rfl⟩
  obtain ⟨a,na,p,e,h⟩ := Nat.find_spec l
  have pn : p≠0 := by
    intro z
    rw [z,map_zero] at e
    exact mul_ne_zero (m.cc_nz na) n e.symm
  refine ⟨a,na,p,e,ConeChart.avoids_of_least pn ?_⟩
  intro d nd q b
  have g := (map_ne_zero_iff positions pos_inj).mpr nd
  have w : m.tables q=m.coeffCone ((positions d)⁻¹*a)*x := by
    change p=m.posC d*q at b
    rw [b,map_mul,m.tables_pos] at e
    change m.coeffCone (positions d)*m.tables q=_ at e
    rw [map_mul,mul_assoc,←e,←mul_assoc,←map_mul,inv_mul_cancel₀ g,map_one,one_mul]
  rw [h]
  exact Nat.find_min' l (show L q.totalDegree from ⟨_,mul_ne_zero (inv_ne_zero g) na,q,w,rfl⟩)

lemma divide_raw {p q : m.BasePoly} (a : m.tables p≠0)
    (j : ConeChart.Avoids p) (t : m.tables p∣m.tables q) : p∣q := by
  have _i := m.basic_span
  obtain ⟨z,h⟩ := t
  obtain ⟨d,nd,r,e⟩ := m.clear_ratio a h
  have y : m.posC d*q=p*r := by
    apply m.tables_inj
    rw [map_mul,h,map_mul,e,mul_left_comm]
  have dv : m.posC d∣p*r := ⟨_,y.symm⟩
  obtain ⟨w,rfl⟩ := ConeChart.cancel_pos m.real_position_prime j nd dv
  rw [mul_left_comm p] at y
  exact ⟨_,mul_left_cancel₀ (m.posC_nonzero nd) y⟩

#print axioms divide_raw
end
end Three.RealPhase.Data
