import TopTransport

/-! Transfer the cone test to integrals on every residual level.
A variation of the quotient field fixing all three angular components
and the base constants fixes every polynomial-in-velocities integral. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable (m : Data) (c : ℝ)

lemma level_branch : LeadingBranch (m.productLevel c) m.system.kin
    (divisorForm m.square (constants c)) := by
  have h := m.regular_forms.dominant m.system.potential (constants c)
  rw [←m.level_eq] at h
  refine ⟨m.principal_face c,lt_of_lt_of_le (by decide : 0<2) h.1,h.2,?_,?_⟩
  · unfold divisorForm
    split
    · exact fun d => m.cone_prime.not_isUnit (isUnit_of_dvd_one d)
    exact m.regular_forms.other
  unfold divisorForm
  split
  · rw [totalDegree_one]
    rw [←map_one (C : K →+* Poly K)]
    exact isHomogeneous_C _ _
  rw [hom_deg m.regular_forms.angular m.regular_forms.prime.ne_zero]
  exact m.regular_forms.angular

lemma base_in (a) (ha : a∈m.system.P.base) :
    cut (m.productLevel c) (C a)∈(m.angularClass c).range := by
  obtain ⟨r,rfl⟩ := ha
  exact ⟨C r,by rw [m.angularClass_apply,angleMap,eval₂Hom_C];rfl⟩

lemma ang_in (i) : cut (m.productLevel c) (m.system.ang i)∈(m.angularClass c).range :=
  ⟨X i,by rw [m.angularClass_apply,angleMap,eval₂Hom_X']⟩

lemma divisor_in : cut (m.productLevel c) (divisorForm m.square (constants c))∈
    (m.angularClass c).range := by
  unfold divisorForm
  split
  · rw [map_one];exact (m.angularClass c).range.one_mem
  let S := (m.angularClass c).range
  have w (i) := S.mul_mem (m.ang_in c i) (m.ang_in c i)
  simp only [square,dot3,map_add,map_mul]
  exact S.add_mem (S.add_mem (w 0) (w 1)) (w 2)

variable {m c} {p : Poly K}

theorem residual_bound {Z : m.ResidualRing c → m.ResidualRing c} (z : Law Z)
    (u : ∀ a∈(m.angularClass c).range, Z a=0)
    (b : CutBound (cut (m.productLevel c)) Z)
    (hp : m.productLevel c∣m.system.flow p) : Z (cut (m.productLevel c) p)=0 := by
  obtain ⟨D,d⟩ := project_cut m.system.flow_law (show m.productLevel c∣m.system.flow (m.productLevel c)
    by rw [m.prod_flow];exact dvd_zero _)
  have l : Compatible (divisorForm m.square (constants c)) D Z :=
    ⟨d.law,z,by rw [d.agree,m.scale_flow,map_zero],u _ (m.divisor_in c)⟩
  have a (r) (hr : r∈m.system.P.base) : D (cut (m.productLevel c) (C r))=0 := by
    rw [d.agree,m.system.flow_C,m.system.dc _ hr,map_zero]
  by_contra bad
  obtain ⟨Y,y,t,f,n,q,v,e,w⟩ := Compatible.transport m.system l (m.level_branch c) m.cone_hom
    b a (fun r hr => u _ (m.base_in c r hr)) (d.agree p |>.trans (cut_zero.mpr hp)) bad
  rw [d.agree] at e
  apply w
  apply principal_killed y t _ v (cut_zero.mp e)
  intro i
  exact f 1 _ (m.system.weight_ang i) (by rw [d.agree,m.system.conserve_ang,map_zero])
    (u _ (m.ang_in c i))

theorem residual_rigidity {E : Type} [Field E] [Algebra (m.ResidualRing c) E]
    [IsFractionRing (m.ResidualRing c) E] {U : E → E} (d : Law U)
    (u : ∀ a∈(m.angularClass c).range, U (algebraMap (m.ResidualRing c) E a)=0)
    (hp : m.productLevel c∣m.system.flow p) :
    U (algebraMap (m.ResidualRing c) E (cut (m.productLevel c) p))=0 := by
  have _i := m.prod_span c
  obtain ⟨Z,z,b,w,nw,e⟩ := m.system.push_over (cut (m.productLevel c)) (cut_onto _) d
    (fun a ha => u _ (m.base_in c a ha))
  have inj := IsFractionRing.injective (m.ResidualRing c) E
  have fixed (a) (ha : a∈(m.angularClass c).range) : Z a=0 := by
    apply inj
    rw [e,u a ha,mul_zero,map_zero]
  have k := e (cut (m.productLevel c) p)
  rw [residual_bound z fixed b hp,map_zero] at k
  exact (mul_eq_zero.mp k.symm).resolve_left ((map_ne_zero_iff _ inj).mpr nw)

#print axioms residual_rigidity
end
end Three.RealPhase.Data
