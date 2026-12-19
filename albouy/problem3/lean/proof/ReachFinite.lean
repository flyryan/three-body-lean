import ReachChain

/-! A single finite list of position equations and a common finite derivative order work for the entire energy and angular momentum level. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple} {e : V ℝ} {σ : Edge → ℝ} {J : V ℝ → Prop}
  {N d : ℕ} {f : Fin d → domain}


def passes (m : Data) (f : Fin d → domain) (N : ℕ) (r : Snapshot) :=
  ∀ i, ∀ j≤N, observe (relative r) (row m f i j)=0

lemma passed : passes m f N r ↔ chain m f N ≤ RingHom.ker (observe (relative r)) := by
  refine ⟨?_,fun a i j b => a (present m f i j b)⟩
  intro a
  change Ideal.span (tests m f N) ≤ RingHom.ker (observe (relative r))
  rw [Ideal.span_le]
  rintro _ ⟨i,j,h,rfl⟩
  exact a i j h

lemma traces (d : stop m f N) (e : passes m f N r) :
    Ideal.span (Set.range f) ≤ (Trace.ideal m r).comap baseMap := by
  have h : chain m f N ≤ Trace.ideal m r :=
    Symmetry.maximal m.law (passed.mp e) (closes d)
  rw [Ideal.span_le,Set.range_subset_iff]
  exact fun i => h (present m f i 0 (Nat.zero_le _))

theorem finite_test (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S)
    (a : Ideal.span (Set.range f)=lifted S) (b : stop m f N)
    (v : r∈m.shell h ℓ) :
    r∈S ↔ passes m f N r := by
  constructor
  · intro i t j _
    exact (derivatives s p c u n v).mp i (f t)
      (a ▸ (Ideal.subset_span (Set.mem_range_self t) :
        f t∈Ideal.span (Set.range f))) j
  intro i
  apply (seed s p c u n v).mpr
  rw [←a]
  exact traces b i

def cut (m : Data) (h : ℝ) (ℓ : V ℝ) (f : Fin d → domain) (N : ℕ) :=
  {r∈m.shell h ℓ | passes m f N r}

theorem finite (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S) (n : Reach.free ℓ S) :
    ∃ (d : ℕ) (f : Fin d → domain) (N : ℕ), Ideal.span (Set.range f)=lifted S ∧
      stop m f N ∧ S=cut m h ℓ f N := by
  obtain ⟨d,f,a⟩ := generators S
  obtain ⟨N,b⟩ := terminates m f
  refine ⟨d,f,N,a,b,?_⟩
  ext r
  exact ⟨fun i => ⟨s i,(finite_test s p c u n a b (s i)).mp i⟩,
    fun i => (finite_test s p c u n a b i.1).mpr i.2⟩

end
end Three.Reach
