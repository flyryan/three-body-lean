import AngularLevel
import PhysicalResult

/-! Conclusions for ordinary trajectories on nonzero single levels.
The fixed angular vector result also identifies the common energy. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable {m : Data} {S : Set Snapshot} {ℓ : V ℝ} {h : ℝ} {r : Snapshot}

lemma read_energy (ok : m.Valid r) :
    observe (relative r) m.H=m.energy r.1 r.2 := by
  change sample r.1.pair r.2.pair m.H=_
  rw [sample_eq (r.1.admissible.mpr ok.1),m.value_H ok.2.2]

lemma read_angular (ok : m.Valid r) :
    observe (relative r) ∘ m.L=m.angular r.1 r.2 := by
  change sample r.1.pair r.2.pair ∘ m.L=_
  rw [sample_eq (r.1.admissible.mpr ok.1),m.value_L ok.2.2]

lemma read_scalar (ok : m.Valid r) (c) : observe (relative r) (sc c)=c := by
  change sample r.1.pair r.2.pair (C (line c))=_
  rw [sample_eq (r.1.admissible.mpr ok.1),at_C,value_line]

lemma read_angle_polynomial (ok : m.Valid r) (F) :
    observe (relative r) (m.byAngle F)=eval (m.angular r.1 r.2) F := by
  have eq : (observe (relative r)).comp m.byAngle=eval (m.angular r.1 r.2) := by
    apply MvPolynomial.ringHom_ext
    · intro c;rw [RingHom.comp_apply,byAngle,eval₂Hom_C,read_scalar ok,eval_C]
    · intro i;rw [RingHom.comp_apply,byAngle,eval₂Hom_X',eval_X];exact congrFun (read_angular ok) i
  exact DFunLike.congr_fun eq F

lemma fixed_H (a : ∀ r∈S, m.Valid r) :
    m.H-sc h∈equationsOf S ↔ ∀ r∈S, m.energy r.1 r.2=h := by
  constructor
  · intro t r u
    have e := t _ (Set.mem_image_of_mem relative u)
    rwa [map_sub,read_energy (a r u),read_scalar (a r u),sub_eq_zero] at e
  · rintro t _ ⟨r,u,rfl⟩
    rw [map_sub,read_energy (a r u),read_scalar (a r u),t r u,sub_self]

lemma fixed_L (a : ∀ r∈S, m.Valid r) :
    (∀ i, m.L i-sc (ℓ i)∈equationsOf S) ↔ ∀ r∈S, m.angular r.1 r.2=ℓ := by
  constructor
  · intro t r u
    funext i
    have e := t i _ (Set.mem_image_of_mem relative u)
    rw [map_sub,read_scalar (a r u),sub_eq_zero] at e
    exact (congrFun (read_angular (a r u)) i).symm.trans e
  · rintro t i _ ⟨r,u,rfl⟩
    rw [map_sub,read_scalar (a r u),sub_eq_zero]
    exact congrFun ((read_angular (a r u)).trans (t _ u)) i

lemma has_snapshot (p : (equationsOf S).IsPrime) : S.Nonempty := by
  by_contra no
  exact p.one_notMem (by
    rintro _ ⟨r,u,rfl⟩
    exact (no ⟨r,u⟩).elim)

lemma invariant_set (a : ∀ r∈S, m.Valid r) (s : m.Persists S) : m.Invariant (equationsOf S) :=
  time_invariant (m.apart_set a) ((m.correspondence a).mp s)

lemma set_iff (a : ∀ r∈S, m.Valid r) (alg : Zeros (equationsOf S)=relative '' S) :
    m.Persists S ↔ m.Invariant (equationsOf S) := by
  refine ⟨invariant_set a,fun u => (m.correspondence a).mpr ?_⟩
  rw [←alg]
  exact propagation u

theorem fixed_energy_iff (a : ∀ r∈S, m.Valid r) (alg : Zeros (equationsOf S)=relative '' S)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height=2)
    (n : h≠0) (onH : ∀ r∈S, m.energy r.1 r.2=h) :
    m.Persists S ↔ ByEquation m.byAngle (equationsOf S) (level m.H h) :=
  (set_iff a alg).trans (energy_level p ht n ((fixed_H a).mpr onH))

theorem fixed_angular_orbits (a : ∀ r∈S, m.Valid r)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height=4)
    (l : ℓ≠0) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ) (st : m.Persists S) :
    ∃! h, (∀ r∈S, m.energy r.1 r.2=h) ∧ equationsOf S∈(m.joint h ℓ).minimalPrimes := by
  obtain ⟨r,u⟩ := has_snapshot p
  have w (f) (v : f∈equationsOf S) := v _ (Set.mem_image_of_mem relative u)
  have k := (angular_point p ht l ((fixed_L a).mpr onL) (read_scalar (a r u)) w).mp
    (invariant_set a st)
  rw [read_energy (a r u)] at k
  refine ⟨_,⟨(fixed_H a).mp (joint_le.mp k.1.2).1,k⟩,?_⟩
  exact fun y v => (v.1 r u).symm

theorem fixed_angular_iff (a : ∀ r∈S, m.Valid r) (alg : Zeros (equationsOf S)=relative '' S)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height=4)
    (l : ℓ≠0) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ) :
    m.Persists S ↔ ∃ h, equationsOf S∈(m.joint h ℓ).minimalPrimes := by
  constructor
  · intro st
    obtain ⟨h,⟨_,k⟩,_⟩ := fixed_angular_orbits a p ht l onL st
    exact ⟨h,k⟩
  · rintro ⟨h,k⟩
    exact (set_iff a alg).mpr (joint_invariant k)

#print axioms fixed_energy_iff
#print axioms fixed_angular_orbits
#print axioms fixed_angular_iff
end
end Three.RealPhase.Data
