import ClosedPath

/-! Every minimal component of an ideal of real states is detected
by the actual states mapping into it. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {S : Set Snapshot}

def piece (S : Set Snapshot) (P : Ideal Phase) :=
  {r∈S | P≤RingHom.ker (observe (relative r))}

lemma avoid (p : P∈(equationsOf S).minimalPrimes) {n : ℕ} (f : Fin n → Phase)
    (s : ∀ i, f i∈P) (t : Finset (Fin n)) :
    ∃ a∉P, ∀ r∈S, observe (relative r) a≠0 → ∀ i∈t, observe (relative r) (f i)=0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨1,p.1.1.one_notMem,by simp⟩
  | @insert i t _ z =>
    obtain ⟨a,u,g⟩ := z
    obtain ⟨k,b,v,w⟩ := multiple_power p (s i)
    refine ⟨a*b,p.1.1.mul_notMem u v,?_⟩
    intro r q e j h
    rw [map_mul] at e
    rcases Finset.mem_insert.mp h with rfl|l
    · have y := w _ (Set.mem_image_of_mem relative q)
      rw [map_mul,map_pow] at y
      exact Classical.byContradiction fun c => mul_ne_zero (right_ne_zero_of_mul e) (pow_ne_zero k c) y
    exact g _ q (left_ne_zero_of_mul e) _ l

theorem piece_equations (p : P∈(equationsOf S).minimalPrimes) :
    equationsOf (piece S P)=P := by
  let := phase_noetherian
  obtain ⟨n,f,v⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian P)
  have e : Ideal.span (Set.range f)=P := v
  obtain ⟨a,u,g⟩ := avoid p f (fun i => e ▸ Ideal.subset_span (Set.mem_range_self i)) Finset.univ
  apply le_antisymm
  · intro y k
    have t : a*y∈equationsOf S := by
      rintro _ ⟨r,b,rfl⟩
      rw [map_mul]
      by_cases l : observe (relative r) a=0
      · rw [l,zero_mul]
      have r0 : r∈piece S P := by
        refine ⟨b,?_⟩
        rw [←e,Ideal.span_le,Set.range_subset_iff]
        exact fun i => g r b l i (Finset.mem_univ _)
      rw [k _ (Set.mem_image_of_mem _ r0),mul_zero]
    exact (p.1.1.mem_or_mem (p.1.2 t)).resolve_left u
  · rintro y k _ ⟨r,b,rfl⟩
    exact b.2 k

lemma applyQ {r : Snapshot} (k : m.Valid r) (f : R) :
    observe (relative r) (embedQ f)=eval r.1.pair f := by
  change sample r.1.pair r.2.pair (C (pos f))=_
  rw [sample_eq (r.1.admissible.mpr k.1),at_C,value_pos]

lemma evalQ {r : Snapshot} (k : m.Valid r) (g : r∈piece S P) (f) (z : f∈projection P) :
    eval r.1.pair f=0 := by
  rw [←applyQ k]
  exact g.2 z

lemma pair_eq (v : Triple) : v.pair=pack (v.b-v.a) (v.c-v.b) := rfl

theorem within (s : S ⊆ m.shell h ℓ) (p : P∈(equationsOf S).minimalPrimes)
    (u : m.Persists S) (k : P.height≤5) {r} (y : r∈piece S P)
    (a b c d : ℝ) (f) (t : f∈projection P) :
    let x := r.1.b-r.1.a
    let v := r.1.c-r.1.b
    eval (pack (a • x + b • v) (c • x + d • v)) f=0 := by
  have w : ∀ z∈S, m.Valid z := fun _ g => (s g).1
  have g : m.Invariant P := stable_prime sc m.law (invariant_set w u) p
  by_cases z : Horizontal P
  · have e : pos f=0 := Classical.byContradiction fun v => z _ v t
    have q := pos_inj (show positions f=positions 0 by rw [map_zero];exact congrArg Subtype.val e)
    simp only [q,map_zero]
  have v : Low m h ℓ P := ⟨p.1.1,k,(level_below s).trans p.1.2,z⟩
  have j := all_moves v p w g
  exact j.closed (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) (evalQ (w _ y.1) y) a b c d f t

#print axioms piece_equations
#print axioms within
end
end Three.RealPhase.Data.Restriction
