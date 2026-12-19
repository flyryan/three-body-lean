import PhaseConverse

/-! The position-dependent case at height five, with a converse.
The only extra condition is on directions of the plane normal.
There remains a question when all six position variables are free. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

/-- Some nonzero polynomial in the two position differences vanishes. -/
def positionRelation (S : Set Snapshot) : Prop :=
  ∃ f : Poly ℝ, f≠0 ∧ ∀ r∈S, eval r.1.pair f=0

/-- The normal directions satisfy a proper projective condition.
The scalar is quantified, so its size cannot encode the area. -/
def planeRelation (S : Set Snapshot) : Prop :=
  ∃ F : MvPolynomial (Fin 3) ℝ, (∃ x y : V ℝ, eval (x ×₃ y) F≠0) ∧
    ∀ r∈S, ∀ t : ℝ, eval (t • ((r.1.b-r.1.a) ×₃ (r.1.c-r.1.b))) F=0

lemma area_nz {F : Normals} (q : ∃ x y : V ℝ, eval (x ×₃ y) F≠0) : atArea F≠0 := by
  obtain ⟨x,y,w⟩ := q
  intro e
  apply w
  rw [←eval_area,e,map_zero]

lemma plane_position (v : planeRelation S) : positionRelation S := by
  obtain ⟨F,n,z⟩ := v
  refine ⟨atArea F,area_nz n,?_⟩
  intro r k
  rw [pair_eq,eval_area]
  simpa only [one_smul] using z _ k 1

lemma horizontal_iff (a : ∀ r∈S, m.Valid r) (p : (equationsOf S).IsPrime) :
    ¬Horizontal (equationsOf S) ↔ positionRelation S := by
  constructor
  · intro g
    obtain ⟨f,t,i,y⟩ := visible p g
    refine ⟨f,?_,?_⟩
    · rintro rfl
      apply y
      rw [map_zero,map_zero,map_zero]
      exact (equationsOf S).zero_mem
    intro r k
    rw [←applyQ (a r k)]
    exact t _ (Set.mem_image_of_mem _ k)
  · rintro ⟨f,w,z⟩ g
    have v : pos f≠0 := fun e => w (pos_inj (show positions f=positions 0 by
      rw [map_zero];exact congrArg Subtype.val e))
    apply g _ v
    rintro _ ⟨r,b,rfl⟩
    exact (applyQ (a r b) f).trans (z _ b)

lemma position_necessity (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=5) (u : m.Persists S) (v : positionRelation S) :
    ℓ=0 ∧ (∃ r∈S, area r≠0) ∧ planeRelation S := by
  have a : ∀ r∈S, m.Valid r := fun _ e => (s e).1
  have z := (m.cartesian_prime_fifth_iff_zero h ℓ).mp
    ⟨S,a,fun _ b => (s b).2.1,fun _ b => (s b).2.2,u,p,t⟩
  have g := (same_prime s).mp p
  rw [cartesian_count a] at t
  have w : equationsOf S∈(equationsOf S).minimalPrimes := ⟨⟨g,le_rfl⟩,fun _ k _ => k.2⟩
  obtain ⟨r,b,e⟩ := noncollinear s w u t.le
  obtain ⟨F,_,l,x,_⟩ := imposed_plane s w u t.le ((horizontal_iff a g).mpr v)
  obtain ⟨i,j,_,y⟩ := clear_pair l
  rw [eval_area] at y
  refine ⟨z,⟨r,b.1,e⟩,F,⟨i,j,y⟩,?_⟩
  exact fun r k => x r ⟨k,fun _ g => g _ (Set.mem_image_of_mem _ k)⟩

lemma position_sufficiency (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=5) (c : m.algebraicOnEnergy h S)
    (w : ∃ r∈S, area r≠0) (v : planeRelation S) : m.Persists S := by
  have a : ∀ r∈S, m.Valid r := fun _ e => (s e).1
  have q := (same_prime s).mp p
  rw [cartesian_count a] at t
  obtain ⟨F,n,z⟩ := v
  have b := dense_part s q w (F:=F) z
  have u := supported_eq m h F
  have j := (restrict_minimal q t.le (level_below s) (area_nz n) (b u)).2
  have g : equationsOf S∈(equationsOf (supported m h F)).minimalPrimes := by
    refine ⟨⟨q,b⟩,fun J r l => j.2 ⟨r.1,?_⟩ l⟩
    exact sup_le ((level_below (show supported m h F ⊆ m.shell h 0 from fun _ e => e.1)).trans r.2)
      (J.span_singleton_le_iff_mem.mpr (r.2 u))
  have d := invariant_set (S:=supported m h F) (fun _ e => e.1.1) (supports m h F)
  exact (set_iff a (physical_closed s c)).mpr (stable_prime sc m.law d g)

theorem position_classification (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (t : (cartEquations S).height=5) (c : m.algebraicOnEnergy h S) :
    m.Persists S ∧ positionRelation S ↔
      ℓ=0 ∧ (∃ r∈S, area r≠0) ∧ planeRelation S := by
  refine ⟨fun e => position_necessity s p t e.1 e.2,?_⟩
  rintro ⟨rfl,w,v⟩
  exact ⟨position_sufficiency s p t c w v,plane_position v⟩

#print axioms position_necessity
#print axioms position_sufficiency
#print axioms position_classification
end
end Three.RealPhase.Data
