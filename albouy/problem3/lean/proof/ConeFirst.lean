import ConePrimitive

/-! The first geometric consequence. A residual integral gives a
Cartesian polynomial on the cone subject to three shear equations
and three divisibility tests. -/
namespace Three
noncomputable section
open MvPolynomial

namespace System
variable {R K : Type} [Field R] [Field K] (M : System R K)
    {p W : Poly K} {e : Edge}

def ConeTest (G : Poly K) (e : Edge) :=
  cut M.kin (M.shear e G)=0 ∧ ∃ r∈M.H.L,
  cut M.kin (det2 (M.q e) (M.vel e)*r)=cut M.kin ((M.q e ⋆₃ M.vel e)*M.oblique e G)

variable [CharZero K] {M}

lemma OnPulse.determinant (h : M.OnPulse e W p) (z : cut M.kin (M.D (M.D p))=0) :
    cut M.kin (det2 (M.q e) (M.vel e)*p)=
    cut M.kin ((M.q e ⋆₃ M.vel e)*W-(M.q e ⋆₃ M.q e)*M.D W) := by
  obtain ⟨Y,l⟩ := project_cut M.law (show M.kin∣M.D M.kin by rw [M.stream_kin];exact dvd_zero _)
  rw [←l.agree,←l.agree] at z
  have t := (h.quotient l).identity l.law (l.vec (M.dq e)) (l.stationary (M.dv e)) z
  rw [l.agree] at t
  simp only [det2,map_mul,map_sub,map_pow,map_dot] at t ⊢
  exact t

lemma cone_shear {G b} (d : M.D G=M.kin*b) (t : Prime M.kin) (e)
    (z : cut M.kin (M.D (M.D (M.pulseRhs e G)))=0) : cut M.kin (M.shear e G)=0 := by
  have _i : (Ideal.span {M.kin}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  have u : cut M.kin (M.vel e ⋆₃ M.vel e)≠0 := (M.edge_pencils e).1.nonzero
    M.weight_kin t.ne_zero (deg_dot (M.velocity e).degree (M.velocity e).degree)
  have v : cut M.kin (-2)≠0 := by
    have a := ((isUnit_iff_ne_zero.mpr (two_ne_zero (α:=K))).map ((cut M.kin).comp C)).ne_zero
    rw [RingHom.comp_apply,map_ofNat] at a
    rw [map_neg];exact neg_ne_zero.mpr a
  rw [M.rhs_second d,map_mul,map_mul] at z
  exact (mul_eq_zero.mp z).resolve_left (mul_ne_zero v u)

end System

namespace RealPhase.Data
variable {m : Data} {p G b k : Poly K}

lemma cone_test (hg : G∈chart.L) (u : m.system.PairLaws G b k) (e : Edge) :
    m.system.ConeTest G e := by
  obtain ⟨r,w,h⟩ := m.system.adjusted_pulse hg m.cone_prime.ne_zero u e
  obtain ⟨v,z⟩ := h.line m.cone_prime w (m.system.rhs_third u.lead e)
  have s := System.cone_shear u.lead m.cone_prime e v
  have a := cone_primitive (m:=m) (m.system.H.scaled_closed m.system.free m.system.dc w)
    (by rw [z];exact m.tables.range.zero_mem)
  obtain ⟨q,g,eq⟩ := (m.raw_range _).mp (cone_primitive w a)
  refine ⟨s,q,g,?_⟩
  rw [map_mul,eq,←map_mul,h.determinant z,map_sub,map_mul _ _ (m.system.D _),
    m.system.rhs_rate u.lead]
  simp only [System.pulseRhs,map_sub,map_mul,s,mul_zero,sub_zero]

theorem principal_tests {c : ℝ} {n : ℕ} (l : p.totalDegree≤n)
    (u : m.productLevel c∣m.system.flow p) (v : ¬m.system.kin∣HC n p) :
    ∃ (a : K) (_ : a≠0) (_ : m.system.D (C a)=0) (G : Poly K) (_ : G∈chart.L)
      (_ : cut m.system.kin G=cut m.system.kin (C a*HC n p)), ∀ e, m.system.ConeTest G e := by
  rw [m.level_eq] at u
  obtain ⟨b,k,d⟩ := m.system.surface_terms m.regular_forms u l
  obtain ⟨a,na,f,g,h,eq,_,_,j⟩ := raw_terms v d
  exact ⟨a,na,f,g,h,eq,cone_test h j⟩

#print axioms principal_tests
end RealPhase.Data
end
end Three
