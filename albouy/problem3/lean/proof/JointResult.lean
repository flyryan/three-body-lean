import FourCuts

/-! The physical corollary and the cardinality statement. The
exceptional set is an upper bound on possible failures, not a claim
that examples exist at the other values. -/
namespace Three.RealPhase.Data
noncomputable section
open Set
variable {m : Data} {P : Ideal Phase} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}

theorem joint_orbits (a : ∀ r∈S, m.Valid r)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height≤5)
    (onH : ∀ r∈S, m.energy r.1 r.2=h) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (t : m.independent h ℓ) (st : m.Persists S) :
    (equationsOf S).height=4 ∧ equationsOf S∈(m.joint h ℓ).minimalPrimes := by
  have u := joint_le.mpr ⟨(fixed_H a).mpr onH,(fixed_L a).mpr onL⟩
  have k := (joint_classification p ht t u).mp (invariant_set a st)
  exact ⟨joint_height t k,k⟩

theorem joint_orbits_iff (a : ∀ r∈S, m.Valid r)
    (alg : Zeros (equationsOf S)=relative '' S)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height≤5)
    (onH : ∀ r∈S, m.energy r.1 r.2=h) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (t : m.independent h ℓ) :
    m.Persists S ↔ equationsOf S∈(m.joint h ℓ).minimalPrimes :=
  (set_iff a alg).trans (joint_classification p ht t
    (joint_le.mpr ⟨(fixed_H a).mpr onH,(fixed_L a).mpr onL⟩))

/-- Any fifth invariant condition forces a specific arithmetic restriction
on the four common values. -/
theorem fifth_algebraic (a : ∀ r∈S, m.Valid r)
    (p : (equationsOf S).IsPrime) (ht : (equationsOf S).height=5)
    (onH : ∀ r∈S, m.energy r.1 r.2=h) (onL : ∀ r∈S, m.angular r.1 r.2=ℓ)
    (st : m.Persists S) : IsAlgebraic m.ratios (m.parameter h ℓ) := by
  by_contra bad
  exact no_fifth p ht bad (joint_le.mpr ⟨(fixed_H a).mpr onH,(fixed_L a).mpr onL⟩)
    (invariant_set a st)

def fifth (m : Data) (h : ℝ) (ℓ : V ℝ) : Prop :=
  ∃ S : Set Snapshot, (∀ r∈S, m.Valid r) ∧ (equationsOf S).IsPrime ∧
    (equationsOf S).height=5 ∧ (∀ r∈S, m.energy r.1 r.2=h) ∧
    (∀ r∈S, m.angular r.1 r.2=ℓ) ∧ m.Persists S

theorem countable_fifth (m : Data) (l : ℓ≠0) : {h | m.fifth h ℓ}.Countable := by
  apply (m.exceptional_countable l).mono
  rintro h ⟨S,a,p,ht,u,v,k⟩
  exact fifth_algebraic a p ht u v k

theorem countable_ideals (m : Data) (l : ℓ≠0) :
    {h | ∃ P : Ideal Phase, P.IsPrime ∧ P.height=5 ∧ m.joint h ℓ≤P ∧ m.Invariant P}.Countable := by
  apply (m.exceptional_countable l).mono
  rintro h ⟨P,p,ht,a,st⟩
  exact Classical.byContradiction (fun bad => no_fifth p ht bad a st)

/-- A real point lies on an algebraic component. This makes no blanket
claim that every component is the closure of its real points. -/
lemma on_component {r : Snapshot} (a : m.Valid r)
    (u : m.energy r.1 r.2=h) (v : m.angular r.1 r.2=ℓ) :
    ∃ P∈(m.joint h ℓ).minimalPrimes, ∀ f∈P, observe (relative r) f=0 := by
  let Q := RingHom.ker (observe (relative r))
  have j : m.joint h ℓ≤Q := fun f b => ((on_joint a h ℓ).mpr ⟨u,v⟩).2 f b
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨P,k,w⟩ := Ideal.exists_minimalPrimes_le j
  exact ⟨P,k,fun _ x => w x⟩

theorem realized_classification (m : Data) (l : ℓ≠0) {a b : ℝ} (lt : a<b) :
    ∃ h∈Set.Ioo a b, m.independent h ℓ ∧ ¬m.fifth h ℓ ∧
      (∃ I q v, (0:ℝ)∈I ∧ m.CartesianMotion I q v ∧
        ∀ t∈I, m.energy (q t) (v t)=h ∧ m.angular (q t) (v t)=ℓ) ∧
      (∃ P∈(m.joint h ℓ).minimalPrimes, P.height=4 ∧ m.Invariant P ∧
        ∃ r, m.Valid r ∧ ∀ f∈P, observe (relative r) f=0) := by
  obtain ⟨h,k,t⟩ := m.many l lt
  obtain ⟨r,e,u,v⟩ := m.realize_joint h ℓ
  obtain ⟨P,w,c⟩ := on_component e u v
  refine ⟨h,k,t,?_,m.orbit_joint _ _,P,w,joint_height t w,joint_invariant w,r,e,c⟩
  rintro ⟨S,g,p,ht,n,r',st⟩
  exact t (fifth_algebraic g p ht n r' st)

#print axioms joint_orbits
#print axioms joint_orbits_iff
#print axioms fifth_algebraic
#print axioms countable_fifth
#print axioms countable_ideals
#print axioms realized_classification
end
end Three.RealPhase.Data
