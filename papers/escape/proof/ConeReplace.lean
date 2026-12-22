import ConeTerms

/-! Lift changes on the kinetic cone.  In particular the second
equation survives replacing G by G+T y. -/
namespace Three
noncomputable section
open MvPolynomial
namespace System
variable {R K : Type} [Field R] [Field K] [CharZero K]
    {M : System R K} {G b k : Poly K}

lemma force_balance (M : System R K) :
    force M.acceleration M.kin=M.D (C M.potential) := by
  have h := M.conserve
  rw [energy,M.flow_law.sub,M.flow_C,sub_eq_zero,flow,motion,M.stream_kin,zero_add] at h
  exact h

omit [CharZero K] in
lemma PairLaws.multiply (u : M.PairLaws G b k) {a : K} (h : M.D (C a)=0) :
    M.PairLaws (C a*G) (C a*b) (C a*k) := by
  refine ⟨?_,?_⟩
  · rw [prodD M.law,h,u.lead];ring
  rw [prodD M.law,prodD (force_law _),h,force_C,show
      0*k+C a*M.D k+(0*G+C a*force M.acceleration G)+C M.potential*(C a*b)=
      C a*(M.D k+force M.acceleration G+C M.potential*b) by ring,
    map_mul,u.lower,mul_zero]

lemma PairLaws.change (u : M.PairLaws G b k) (y : Poly K) :
    M.PairLaws (G+M.kin*y) (b+M.D y) (k-C M.potential*y) := by
  refine ⟨?_,?_⟩
  · rw [M.law.add,prodD M.law,M.stream_kin,u.lead];ring
  rw [M.law.sub,prodD M.law,(force_law _).add,prodD (force_law _),M.force_balance]
  have d := u.lower
  have z : cut M.kin M.kin=0 := cut_zero.mpr (dvd_refl _)
  simp only [map_add,map_mul,map_sub,z] at d ⊢
  linear_combination d

lemma PairLaws.rigid (u : M.PairLaws G b k) (nz : M.kin≠0) (g : G∈M.H.L) :
    Rigid M.P b := by
  intro σ s
  have w := congrArg (MvPolynomial.map σ) u.lead
  rw [s.diff M.free M.dc,M.H.rigid g σ s,u.lead,map_mul,M.kinetic_rigid σ s] at w
  exact mul_left_cancel₀ nz w.symm
end System

namespace RealPhase.Data
variable {m : Data} {p b k : Poly K}

theorem raw_terms (n : ¬m.system.kin∣p) (u : m.system.PairLaws p b k) :
    ∃ (a : K) (_ : a≠0) (_ : m.system.D (C a)=0) (G : Poly K) (_ : G∈chart.L)
      (_ : cut m.system.kin G=cut m.system.kin (C a*p)) (b' k' : Poly K),
      m.system.PairLaws G b' k' := by
  have _i := m.cone_span
  have v : cut m.system.kin (m.system.D p)=0 := cut_zero.mpr ⟨b,u.lead⟩
  obtain ⟨a,na,r,z⟩ := cone_free n (by rw [v];exact dvd_zero _)
  have h : m.system.D (C a)=0 := by
    apply cone_low (m:=m) (free_coeff m.system.free m.system.dc a).totalDegree_le
    rw [prodD m.system.law,map_add,map_mul,map_mul _ (C a),v,mul_zero,add_zero] at z
    exact (mul_eq_zero.mp z).resolve_right (fun w => n (cut_zero.mp w))
  obtain ⟨G,g,e⟩ := (m.raw_range _).mp r
  obtain ⟨y,eq⟩ := cut_zero.mp (show cut m.system.kin (G-C a*p)=0 by rw [map_sub,e,sub_self])
  refine ⟨a,na,h,G,g,e,C a*b+m.system.D y,C a*k-C m.system.potential*y,?_⟩
  rw [show G=C a*p+m.system.kin*y by rw [←eq];ring]
  exact (u.multiply h).change y

#print axioms raw_terms
end RealPhase.Data
end
end Three
