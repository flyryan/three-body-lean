import OrbitResult

/-! Final statement on ordinary triples. All hypotheses that involve the
motion itself now refer to the Cartesian positions and velocities. -/
namespace Three.RealPhase
noncomputable section
open MvPolynomial Set Filter Topology

abbrev Snapshot := Triple × Triple
def relative (r : Snapshot) : State := (r.1.pair,r.2.pair)
def equationsOf (S : Set Snapshot) := Vanish (relative '' S)

namespace Data
variable (m : Data)
def Valid (r : Snapshot) := r.1.apart ∧ m.Centered r.1 ∧ m.Centered r.2
def Persists (S : Set Snapshot) : Prop :=
  ∀ ⦃I p v⦄, m.CartesianMotion I p v → ∀ ⦃s t⦄, s∈I → t∈I →
    (p s,v s)∈S → (p t,v t)∈S
def restore (x : State) : Snapshot := (m.body x.1,m.body x.2)

lemma restore_rel {r} (a : m.Valid r) : m.restore (relative r)=r :=
  Prod.ext (m.centered_body a.2.1) (m.centered_body a.2.2)
lemma rel_restore (x) : relative (m.restore x)=x :=
  Prod.ext (m.body_pair _) (m.body_pair _)
lemma apart_set {S} (a : ∀ r∈S, m.Valid r) : ∀ x∈relative '' S, regular x := by
  rintro _ ⟨r,h,rfl⟩
  exact r.1.admissible.mpr (a r h).1

lemma correspondence {S} (a : ∀ r∈S, m.Valid r) :
    m.Persists S ↔ Preserved m (relative '' S) := by
  constructor
  · rintro h I z c s t hs ht ⟨r,k,e⟩
    have l : m.restore (z s)∈S := by rw [←e,m.restore_rel (a r k)];exact k
    exact ⟨m.restore (z t),h c.lift hs ht l,m.rel_restore _⟩
  · intro h I p v c s t hs ht r
    obtain ⟨w,k,e⟩ := h c.project hs ht ⟨(p s,v s),r,rfl⟩
    have y : m.Valid (p t,v t) := ⟨c.apart t ht,c.center t ht,c.velocity t ht⟩
    have eq := congrArg m.restore (show relative w=relative (p t,v t) from e)
    rw [m.restore_rel (a w k),m.restore_rel y] at eq
    exact eq ▸ k

theorem local_existence {p v} (a : m.Valid (p,v)) :
    ∃ I q w, (0:ℝ)∈I ∧ q 0=p ∧ w 0=v ∧ m.CartesianMotion I q w := by
  obtain ⟨I,z,h,e,c⟩ := m.launch (x:=relative (p,v)) (p.admissible.mpr a.1)
  have k := (congrArg m.restore e).trans (m.restore_rel a)
  exact ⟨I,_,_,h,congrArg Prod.fst k,congrArg Prod.snd k,c.lift⟩

/-- Necessity only needs the ideal of equations of the preserved
physical set to be a nonzero height-one prime. A second valid real
snapshot witnesses that the relation is not an identity. -/
theorem cartesian_result {S : Set Snapshot}
    (a : ∀ r∈S, m.Valid r) (d : Divisor (equationsOf S)) (h : m.Persists S) :
    ∃ F : InvariantPolynomial ℝ, F≠0 ∧ m.relation F≠0 ∧
      equationsOf S∈(Ideal.span {m.relation F}).minimalPrimes ∧
      (∀ r∈S, eval (m.readForms r.1 r.2) F=0) ∧
      ∃ r, m.Valid r ∧ eval (m.readForms r.1 r.2) F≠0 := by
  have s := time_invariant (m.apart_set a) ((m.correspondence a).mp h)
  obtain ⟨F,nf,n,g,b⟩ := m.consequence d s
  obtain ⟨p,v,l,x,y,z⟩ := realized m n
  refine ⟨F,nf,n,b,?_,(p,v),⟨l,x,y⟩,z⟩
  intro r k
  rw [←read_relation m (a r k).1 (a r k).2.2]
  exact g (relative r) ⟨r,k,rfl⟩

/-- For a real algebraic set of centered, regular snapshots, the
classification is an equivalence. Algebraicity here means that the
equations recover exactly that set among the regular real states. -/
theorem cartesian_iff {S : Set Snapshot}
    (a : ∀ r∈S, m.Valid r) (d : Divisor (equationsOf S))
    (alg : Zeros (equationsOf S)=relative '' S) :
    m.Persists S ↔ ∃ F : InvariantPolynomial ℝ, F≠0 ∧ m.relation F≠0 ∧
      equationsOf S∈(Ideal.span {m.relation F}).minimalPrimes :=
  (m.correspondence a).trans (actual_iff m alg d)

#print axioms local_existence
#print axioms cartesian_result
#print axioms cartesian_iff
end Data
end
end Three.RealPhase
