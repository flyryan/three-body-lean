import Propagation

/-! Vanishing ideals and ordinary motions. The bridge also works at
singular real points of the invariant hypersurface. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial Set Filter Topology

def Vanish (S : Set State) : Ideal Phase where
  carrier := {f | ∀ x∈S, observe x f=0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := fun {p q} hp hq x h => by rw [map_add,hp x h,hq x h,zero_add]
  smul_mem' := fun a p hp x h => by
    change observe x (a*p)=0
    rw [map_mul,hp x h,mul_zero]

lemma vanish_iff {x : State} {S : Set State} (hx : x∈S) (p) (h : p∈Vanish S) :
    observe x p=0 := h x hx

theorem time_invariant {m : Data} {S : Set State}
    (ok : ∀ x∈S, regular x) (st : Preserved m S) : m.Invariant (Vanish S) := by
  intro p hp x hx
  obtain ⟨I,z,t,e,c⟩ := m.launch (ok _ hx)
  have hz : z 0∈S := e.symm ▸ hx
  have r : ∀ᶠ u in 𝓝 (0:ℝ), u∈I := c.op.mem_nhds t
  have ev : (fun u => observe (z u) p) =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) :=
    r.mono fun u hu => vanish_iff (st c t hu hz) p hp
  have d := (c.chain t p).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ev)
  rwa [e] at d

lemma regular_algebraic {S : Set State} (eq : Zeros (Vanish S)=S) :
    ∀ x∈S, regular x := fun _ h => (show _∈Zeros (Vanish S) from eq.symm ▸ h).1

/-- Any invariant hypersurface of the real state space, described by
its full vanishing ideal, is exactly a component of a relation among the
classical conserved quantities. The right side concerns prime ideals. -/
theorem actual_iff (m : Data) {S : Set State}
    (alg : Zeros (Vanish S)=S) (one : Divisor (Vanish S)) :
    Preserved m S ↔ ∃ F : InvariantPolynomial ℝ, F≠0 ∧ m.relation F≠0 ∧
      Vanish S∈(Ideal.span {m.relation F}).minimalPrimes := by
  rw [←m.hypersurface one]
  exact ⟨time_invariant (regular_algebraic alg),fun h => alg ▸ propagation h⟩

theorem realized (m : Data) {F} (n : m.relation F≠0) :
    ∃ p v, p.apart ∧ m.Centered p ∧ m.Centered v ∧ eval (m.readForms p v) F≠0 := by
  by_contra! bad
  apply n
  apply faithful_phase
  intro q a w
  rw [map_zero]
  have h : Apart (m.body q).pair := by rwa [m.body_pair]
  have u := m.value_relation (m.body_centered w) h F
  rw [bad _ _ ((m.body q).admissible.mp h) (m.body_centered q) (m.body_centered w),
    m.body_pair w] at u
  simpa only [←sample_eq,m.body_pair] using u

lemma read_relation (m : Data) {p v : Triple} (a : p.apart) (c : m.Centered v) (F) :
    observe (p.pair,v.pair) (m.relation F)=eval (m.readForms p v) F := by
  change sample p.pair v.pair (m.relation F)=_
  rw [sample_eq (p.admissible.mpr a),m.value_relation c]

theorem necessary (m : Data) {S : Set State} (ok : ∀ x∈S, regular x)
    (h : Preserved m S) (d : Divisor (Vanish S)) :
    ∃ F : InvariantPolynomial ℝ, F≠0 ∧ Vanish S∈(Ideal.span {m.relation F}).minimalPrimes ∧
      (∀ p v : Triple, p.apart → m.Centered v → (p.pair,v.pair)∈S → eval (m.readForms p v) F=0) ∧
      ∃ p v : Triple, p.apart ∧ m.Centered p ∧ m.Centered v ∧ eval (m.readForms p v) F≠0 := by
  obtain ⟨F,nf,n,i,k⟩ := m.consequence d (time_invariant ok h)
  exact ⟨F,nf,k,fun _ _ a c e => (read_relation m a c F).symm.trans (i _ e),realized m n⟩

#print axioms actual_iff
#print axioms necessary
end
end Three.RealPhase
