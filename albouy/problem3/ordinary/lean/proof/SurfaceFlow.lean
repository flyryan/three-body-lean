import CutFlow

/-! A necessary consequence for the remaining invariant prime on any
joint level. The coefficient field and the derivation are the original
ones, even though factoriality was proved after adjoining i. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable (m : Data)

lemma level_eq (c : ℝ) :
    m.productLevel c=surface m.system.kin m.square m.system.potential (constants c) := by
  unfold productLevel surface System.energy divisorForm
  by_cases h : c=0
  · rw [ite_eq_left h,h,map_zero,ite_eq_left rfl,mul_one,map_zero,sub_zero]
  · rw [ite_eq_right h,ite_eq_right ((map_ne_zero_iff _ constants.injective).mpr h)]

lemma prod_prime (c : ℝ) : Prime (m.productLevel c) :=
  by rw [m.level_eq];exact m.regular_forms.prime_surface _ _

lemma sq_flow : m.system.flow m.square=0 := by
  have z : m.system.flow ∘ m.system.ang=0 := funext m.system.conserve_ang
  rw [square,dif_dot m.system.flow_law,z,dot_zero,zero_dot,zero_add]

lemma prod_flow (c : ℝ) : m.system.flow (m.productLevel c)=0 := by
  rw [productLevel]
  split
  · exact m.system.conserve
  · rw [m.system.flow_law.sub,prodD m.system.flow_law,m.system.conserve,m.sq_flow,
      zero_mul,mul_zero,zero_add,←embed_sc]
    change 0-m.system.flow (ι (C (line c)))=0
    rw [m.flow_line,sub_zero]

local instance : Fact (∀ r : K, r^2≠ -1+0*r) :=
  ⟨fun r => by rw [zero_mul,add_zero];exact no_i r⟩

lemma extend_surface (g c : K) :
    PlusI.extendP K (surface m.system.kin m.square g c)=
      surface (m.system.castT (PlusI.inc K))
        ((m.system.castL (PlusI.inc K)) ⋆₃ (m.system.castL (PlusI.inc K)))
        (PlusI.inc K g) (PlusI.inc K c) := by
  have e : PlusI.extendP K (divisorForm m.square c)=divisorForm
      ((m.system.castL (PlusI.inc K)) ⋆₃ (m.system.castL (PlusI.inc K))) (PlusI.inc K c) := by
    unfold divisorForm
    by_cases t : c=0
    · rw [ite_eq_left t,t,map_zero,ite_eq_left rfl,map_one]
    · rw [ite_eq_right t,ite_eq_right ((map_ne_zero_iff _ (PlusI.injective K)).mpr t),
        square,map_dot]
      rfl
  rw [surface,map_sub,map_mul,map_sub,PlusI.extend_C,PlusI.extend_C,e];rfl

theorem complex_ufd (g c : K) :
    UniqueFactorizationMonoid
      (PlusI (Three.hypersurface (surface m.system.kin m.square g c))) := by
  apply PlusI.split_factorial
  rw [m.extend_surface]
  exact m.factorial_over (PlusI.inc K) (PlusI.j_sq K) _ _

theorem quotient_factorial (c : ℝ) :
    UniqueFactorizationMonoid (PlusI (Three.hypersurface (m.productLevel c))) := by
  rw [m.level_eq]
  exact m.complex_ufd _ _

variable {m} {c : ℝ} {J : Ideal (Poly K)}

theorem Candidate.darboux (t : m.Candidate c J) :
    ∃ f∈J, ¬m.productLevel c∣f ∧ ∃ b, m.productLevel c∣m.system.flow f-b*f :=
  cut_darboux (m.prod_prime c) (m.quotient_factorial c) t.prime t.height t.level
    m.system.flow_law (by rw [m.prod_flow];exact dvd_zero _) t.stable

theorem fifth_darboux {h : ℝ} {ℓ : V ℝ} (l : ℓ≠0) (f : m.fifth h ℓ) :
    let c := h*(ℓ ⋆₃ ℓ)
    ∃ J, m.Candidate c J ∧
      ∃ p∈J, ¬m.productLevel c∣p ∧ ∃ b, m.productLevel c∣m.system.flow p-b*p := by
  obtain ⟨J,k⟩ := candidate_orbits l f
  exact ⟨J,k,k.darboux⟩
#print axioms complex_ufd
#print axioms Candidate.darboux
#print axioms fifth_darboux
end
end Three.RealPhase.Data
