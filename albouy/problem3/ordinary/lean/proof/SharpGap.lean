import PlaneAxis

/-! The fifth-equation dichotomy for ordinary spatial states. -/
namespace Three.RealPhase.Data
noncomputable section

/-- A real component of the four level equations plus the plane equation.
The point in the last field is a genuine noncollinear regular snapshot. -/
structure AxisBranch (m : Data) (h : ℝ) (S : Set Snapshot) : Prop where
  valid : ∀ r∈S, m.Valid r
  exactSet : Zeros (equationsOf S)=relative '' S
  persists : m.Persists S
  energy : ∀ r∈S, m.energy r.1 r.2=h
  angular : ∀ r∈S, m.angular r.1 r.2=0
  plane : ∀ r∈S, inAxisPlane r
  component : equationsOf S∈(Ideal.span (m.planeSet h)).minimalPrimes
  height : (equationsOf S).height=5
  level : ∃ Q∈(m.joint h 0).minimalPrimes, Q<equationsOf S ∧ Q.height=4
  witness : ∃ r∈S, observe (relative r) minorXY≠0

theorem axis_branch (m : Data) (h : ℝ) : ∃ S, m.AxisBranch h S := by
  obtain ⟨F,_,φ,w⟩ := genericOn (Plane.axis_free m h) (fun _ u => u.1.1)
  let : CharZero F := charZero_into (φ.comp sc)
  have nx := w.nonzero _ (fun _ u => u.1.2.2.2.1)
  have nm := w.nonzero _ (fun _ u => u.1.2.2.2.2.1)
  have nr := w.nonzero _ (fun _ u => u.1.2.2.2.2.2)
  have v (r) (k : r∈m.planeSet h) : φ r=0 := w.zero _ (fun _ u => u.1.2.1 r k)
  have t (r) (k : r∈m.planeSet h) : φ (m.derivative r)=0 := by
    rcases m.plane_D r k with e|e
    · rw [e];exact w.zero _ (fun _ u => u.1.2.2.1)
    · rw [e,map_zero]
  have c : Controls m.planeParams (m.planeSet h) φ := m.plane_controls h nx nm nr
  have j := c.minimal sc w.free v
  have p := j.1.1
  have d : m.Invariant (RingHom.ker φ) := c.preserves w.free v m.law t
  obtain ⟨ht,lv⟩ := m.plane_height p nm nx j nr
  let S := m.restore '' Zeros (RingHom.ker φ)
  have valid : ∀ r∈S, m.Valid r := by
    rintro _ ⟨s,k,rfl⟩
    refine ⟨(m.body s.1).admissible.mp ?_,m.body_centered _,m.body_centered _⟩
    rw [m.body_pair]
    exact k.1
  have image : relative '' S=Zeros (RingHom.ker φ) := by
    ext x
    constructor
    · rintro ⟨_,⟨s,e,rfl⟩,rfl⟩
      rwa [m.rel_restore]
    · intro e
      exact ⟨m.restore x,⟨x,e,rfl⟩,m.rel_restore _⟩
  have eq : equationsOf S=RingHom.ker φ := by rw [equationsOf,image,w.compatible]
  have alg : Zeros (equationsOf S)=relative '' S := by rw [eq,image]
  have a : m.joint h 0≤equationsOf S := by rw [eq];exact (m.plane_le.mp j.1.2).2
  obtain ⟨u,l⟩ := joint_le.mp a
  refine ⟨S,valid,alg,(set_iff valid alg).mpr (by rw [eq];exact d),
    (fixed_H valid).mp u,(fixed_L valid).mp l,?_,by rw [eq];exact j,
    by rw [eq];exact ht,by rw [eq];exact lv,?_⟩
  · intro r hr
    apply axis_at (valid _ hr)
    intro x hx y hy
    have b : projected x y∈equationsOf S := by
      rw [eq];exact w.zero _ (fun _ k => k.2 x hx y hy)
    exact b _ (Set.mem_image_of_mem _ hr)
  · by_contra! bad
    have b : minorXY∈equationsOf S := by
      rintro _ ⟨r,e,rfl⟩
      exact bad r e
    rw [eq] at b
    exact nm b

theorem zero_fifth (m : Data) (h : ℝ) : m.fifth h 0 := by
  obtain ⟨S,k⟩ := m.axis_branch h
  exact ⟨S,k.valid,k.component.1.1,k.height,k.energy,k.angular,k.persists⟩

theorem fifth_iff_zero (m : Data) (h : ℝ) (ℓ : V ℝ) :
    m.fifth h ℓ ↔ ℓ=0 :=
  ⟨fun f => Classical.byContradiction fun l => m.fifth_excluded h l f,
    fun e => e.symm ▸ m.zero_fifth h⟩

/-- Primeness and algebraicity of the starting set are unnecessary in
the exclusion direction. The converse has a prime algebraic witness. -/
theorem fifth_orbits_iff_zero (m : Data) (h : ℝ) (ℓ : V ℝ) :
    (∃ S : Set Snapshot, (∀ r∈S, m.Valid r) ∧
      (∀ r∈S, m.energy r.1 r.2=h) ∧ (∀ r∈S, m.angular r.1 r.2=ℓ) ∧
      m.Persists S ∧ (equationsOf S).height=5) ↔ ℓ=0 := by
  constructor
  · rintro ⟨S,a,b,c,k,v⟩
    exact Classical.byContradiction fun t => no_fifth_orbits a b c t k v
  · intro t
    obtain ⟨S,a,_,b,c,k,v⟩ := (m.fifth_iff_zero h ℓ).mpr t
    exact ⟨S,a,c,k,v,b⟩

#print axioms axis_branch
#print axioms zero_fifth
#print axioms fifth_iff_zero
#print axioms fifth_orbits_iff_zero
end
end Three.RealPhase.Data
