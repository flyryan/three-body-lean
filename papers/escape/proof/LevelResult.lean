import Realize

/-! Physical witnesses that the remaining constraint is genuine already
on the same energy level. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

variable {m : Data} {S : Set Snapshot} {h : ℝ}

theorem fixed_energy_orbits (a : ∀ r∈S, m.Valid r)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height=2)
    (n : h≠0) (onH : ∀ r∈S, m.energy r.1 r.2=h) (st : m.Persists S) :
    ∃ F : MvPolynomial (Fin 3) ℝ, F≠0 ∧
      equationsOf S∈(level m.H h ⊔ Ideal.span {m.byAngle F}).minimalPrimes ∧
      (∀ r∈S, eval (m.angular r.1 r.2) F=0) ∧
      ∃ r, m.Valid r ∧ m.energy r.1 r.2=h ∧ eval (m.angular r.1 r.2) F≠0 := by
  obtain ⟨F,nf,v,_,k⟩ :=
    (energy_level p ht n ((fixed_H a).mpr onH)).mp (invariant_set a st)
  refine ⟨F,nf,k,?_,?_⟩
  · intro r hr
    rw [←read_angle_polynomial (a r hr)]
    exact v _ (Set.mem_image_of_mem relative hr)
  · by_contra! bad
    apply nf
    apply MvPolynomial.funext
    intro ℓ
    obtain ⟨r,u,w,z⟩ := m.realize_joint h ℓ
    rw [map_zero,←z]
    exact bad _ u w

theorem launch_joint (m : Data) (h : ℝ) (ℓ : V ℝ) :
    ∃ I q v, (0:ℝ)∈I ∧ m.CartesianMotion I q v ∧ m.energy (q 0) (v 0)=h ∧
      m.angular (q 0) (v 0)=ℓ := by
  obtain ⟨⟨p,v⟩,u,a,b⟩ := m.realize_joint h ℓ
  obtain ⟨I,z,w,t,r,s,c⟩ := m.local_existence u
  exact ⟨I,z,w,t,c,by rw [r,s];exact a,by rw [r,s];exact b⟩


lemma on_joint {r : Snapshot} (a : m.Valid r) (h : ℝ) (ℓ : V ℝ) :
    relative r∈Zeros (m.joint h ℓ) ↔ m.energy r.1 r.2=h ∧ m.angular r.1 r.2=ℓ := by
  have u : ∀ s∈({r} : Set Snapshot), m.Valid s := by simpa using a
  have e : relative r∈Zeros (m.joint h ℓ) ↔ m.joint h ℓ≤equationsOf {r} := by
    constructor
    · rintro ⟨_,v⟩ f b _ ⟨w,k,rfl⟩
      rw [Set.mem_singleton_iff.mp k]
      exact v f b
    · exact fun l => ⟨r.1.admissible.mpr a.1,fun f b =>
        l b _ (Set.mem_image_of_mem relative (Set.mem_singleton r))⟩
  rw [e,joint_le,fixed_H u,fixed_L u]
  simp

theorem orbit_joint (m : Data) (h : ℝ) (ℓ : V ℝ) :
    ∃ I q v, (0:ℝ)∈I ∧ m.CartesianMotion I q v ∧
      ∀ t∈I, m.energy (q t) (v t)=h ∧ m.angular (q t) (v t)=ℓ := by
  obtain ⟨I,q,v,k,c,u,w⟩ := m.launch_joint h ℓ
  have a (t) (e : t∈I) : m.Valid (q t,v t) := ⟨c.apart t e,c.center t e,c.velocity t e⟩
  refine ⟨I,q,v,k,c,fun t ht => (on_joint (a t ht) h ℓ).mp ?_⟩
  exact propagation (m.joint_stable h ℓ) c.project k ht ((on_joint (a 0 k) h ℓ).mpr ⟨u,w⟩)

#print axioms orbit_joint
#print axioms fixed_energy_orbits
#print axioms launch_joint
end
end Three.RealPhase.Data
