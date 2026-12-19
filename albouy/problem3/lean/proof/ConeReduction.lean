import SurfaceDegree

/-! A necessary pair of polynomial identities for a possible fifth constraint. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable (m : Data)

lemma principal_face (c : ℝ) : Face (m.productLevel c) m.system.kin
    (divisorForm m.square (constants c)) := by
  rw [m.level_eq]
  exact m.regular_forms.face _ _

lemma scale_flow (c : ℝ) :
    m.system.flow (divisorForm m.square (constants c))=0 := by
  unfold divisorForm
  split
  · exact m.system.flow_law.one
  · exact m.sq_flow

variable {m} {c : ℝ} {J : Ideal (Poly K)}

lemma small_factor {p a : Poly K} (k : Cofactor m.system.flow (m.productLevel c) p a)
    (n : ¬m.productLevel c ∣ p) (v : MinimalLift (m.productLevel c) a) :
    a.totalDegree≤1 := by
  have t : m.productLevel c∣m.system.flow (m.productLevel c) := by
    rw [m.prod_flow];exact dvd_zero _
  rw [m.level_eq] at t k n v
  exact m.regular_forms.degree m.system.flow_law t m.system.conserve m.sq_flow
    m.system.flow_deg k n v

theorem Candidate.leading (t : m.Candidate c J) :
    ∃ q∈J, ¬m.system.kin∣headForm q ∧ ¬m.productLevel c∣q ∧
      ∃ b : Poly K, b.totalDegree≤1 ∧ Cofactor m.system.flow (m.productLevel c) q b ∧
        m.system.kin∣ m.system.D (headForm q) - HC 1 b * headForm q := by
  obtain ⟨p,hp,np,a,k⟩ := t.darboux
  have e : Cofactor m.system.flow (m.productLevel c) p a := by
    have r := cut_zero.mpr k
    rwa [map_sub,sub_eq_zero] at r
  obtain ⟨b,be,bm⟩ := least_lift (m.productLevel c) a
  have d := small_factor (e.replace be) np bm
  have u := m.principal_face c
  obtain ⟨n,q,y,w⟩ := u.expose p np
  have j := e.move m.system.flow_law (by rw [m.prod_flow];exact dvd_zero _) (m.scale_flow c) y be
  have hq : q∈J := by
    rw [←cut_mem t.level,y,cut_mem t.level]
    exact J.mul_mem_left _ hp
  have nq : ¬m.productLevel c∣q := fun r => w (dvd_trans u.divides (head_dvd r (nz_of_head w)))
  exact ⟨q,hq,w,nq,b,d,j,m.system.flow_initial u.divides j d⟩

theorem fifth_leading {h : ℝ} {ℓ : V ℝ} (l : ℓ≠0) (f : m.fifth h ℓ) :
    let c := h*(ℓ ⋆₃ ℓ)
    ∃ J, m.Candidate c J ∧
      ∃ q∈J, ¬m.system.kin∣headForm q ∧ ¬m.productLevel c∣q ∧
      ∃ b : Poly K, b.totalDegree≤1 ∧ Cofactor m.system.flow (m.productLevel c) q b ∧
        m.system.kin∣ m.system.D (headForm q) - HC 1 b * headForm q := by
  obtain ⟨J,k⟩ := candidate_orbits l f
  exact ⟨J,k,k.leading⟩

end
end Three.RealPhase.Data
