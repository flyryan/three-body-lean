import FramePlane

/-! The fixed-plane condition includes the velocity equations.
It is propagated by the ordinary equations even through collinearity. -/
namespace Three.RealPhase.Data.Frame
noncomputable section

variable {m : Data} {h : ℝ} {ℓ : V ℝ}
def planeIdeal (ℓ : V ℝ) := Ideal.span (dot ℓ '' columns)

lemma span_stable {T : Set Phase} (w : ∀ f∈T, m.derivative f∈Ideal.span T) :
    m.Invariant (Ideal.span T) := by
  let A := Ideal.span T
  let K : Ideal Phase :=
    { carrier := {x | x∈A ∧ m.derivative x∈A}
      zero_mem' := ⟨A.zero_mem,by rw [m.law.zero];exact A.zero_mem⟩
      add_mem' := by
        rintro a b ⟨i,u⟩ ⟨j,v⟩
        exact ⟨A.add_mem i j,by rw [m.law.add];exact A.add_mem u v⟩
      smul_mem' := by
        rintro a b ⟨i,u⟩
        refine ⟨A.smul_mem a i,?_⟩
        change m.derivative (a*b)∈A
        rw [prodD m.law]
        exact A.add_mem (A.mul_mem_left _ i) (A.mul_mem_left _ u) }
  have l : A≤K := Ideal.span_le.mpr fun f e => ⟨Ideal.subset_span e,w f e⟩
  exact fun _ a => (l a).2

lemma normal_mem {v : V Phase} (t : v∈columns) : dot ℓ v∈planeIdeal ℓ :=
  Ideal.subset_span (Set.mem_image_of_mem _ t)

lemma force_mem (m : Data) (ℓ : V ℝ) (u : Edge → ℝ) :
    dot ℓ (m.total u)∈planeIdeal ℓ := by
  have x : dot ℓ Xcol∈planeIdeal ℓ := normal_mem (by simp [Xcol,columns])
  have y : dot ℓ Ycol∈planeIdeal ℓ := normal_mem (by simp [Ycol,columns])
  have z : dot ℓ (edgeP .z)∈planeIdeal ℓ := by
    rw [show edgeP .z=Xcol+Ycol by
      rw [Xcol,Ycol,←position_edge,←position_edge,←position_edge];rfl,dot,dot_add]
    exact (planeIdeal ℓ).add_mem x y
  have e (i) : dot ℓ (m.forcePart u i)∈planeIdeal ℓ := by
    rw [dot,forcePart,dot_mul]
    apply (planeIdeal ℓ).mul_mem_left
    cases i <;> [exact x;exact y;exact z]
  have n (v : V Phase) : dot ℓ (-v)= -dot ℓ v := by simp [dot,dot3];ring
  rw [total,n,dot,dot_add,dot_add]
  exact (planeIdeal ℓ).neg_mem ((planeIdeal ℓ).add_mem
    ((planeIdeal ℓ).add_mem (e _) (e _)) (e _))

lemma plane_stable (m : Data) (ℓ : V ℝ) : m.Invariant (planeIdeal ℓ) := by
  apply span_stable
  rintro _ ⟨v,g,rfl⟩
  rw [dot,dif_dot m.law,m.dvec,zero_dot,zero_add]
  change dot ℓ (m.derivative ∘ v)∈planeIdeal ℓ
  simp only [columns,Set.mem_insert_iff,Set.mem_singleton_iff] at g
  rcases g with rfl|rfl|rfl|rfl
  · rw [m.dpos];exact normal_mem (by simp [columns])
  · rw [m.dpos];exact normal_mem (by simp [columns])
  · rw [m.force_left];exact force_mem _ _ _
  · rw [m.force_right];exact force_mem _ _ _

lemma combined (m : Data) (h : ℝ) (ℓ : V ℝ) :
    m.Invariant (m.joint h ℓ ⊔ planeIdeal ℓ) := by
  intro f hf
  obtain ⟨a,u,b,v,rfl⟩ := Submodule.mem_sup.mp hf
  rw [m.law.add]
  exact Submodule.mem_sup.mpr ⟨_,m.joint_stable h ℓ _ u,_,plane_stable m ℓ _ v,rfl⟩

lemma valid_planar : ∀ r∈planar m h ℓ, m.Valid r := fun _ k => k.1.1

lemma locus (m : Data) (h : ℝ) (ℓ : V ℝ) :
    Zeros (m.joint h ℓ ⊔ planeIdeal ℓ)=relative '' planar m h ℓ := by
  apply exact_locus valid_planar
  intro r ok
  rw [sup_le_iff,level_zero ok,planeIdeal,Ideal.span_le,Set.image_subset_iff]
  exact and_congr_right fun _ => (plane_columns ok).symm

theorem planar_persists (m : Data) (h : ℝ) (ℓ : V ℝ) : m.Persists (planar m h ℓ) := by
  rw [m.correspondence valid_planar,←locus]
  exact propagation (combined m h ℓ)

theorem planar_alg (m : Data) (h : ℝ) (ℓ : V ℝ) : m.algebraicOnEnergy h (planar m h ℓ) :=
  exact_on_energy valid_planar (fun _ k => k.1.2.1) (exact_vanish (locus m h ℓ))

theorem planar_real (m : Data) (h : ℝ) (l : ℓ≠0) :
    planar m h ℓ ⊂ m.shell h ℓ ∧ (planar m h ℓ).Nonempty ∧
    m.Persists (planar m h ℓ) ∧ m.algebraicOnEnergy h (planar m h ℓ) ∧
    (cartEquations (planar m h ℓ)).height=6 := by
  obtain ⟨A⟩ := axes ℓ
  obtain ⟨_,⟨⟨r,k,_⟩,_⟩,_⟩ := flat_open A m h 1 one_ne_zero
  have u := six_proper m h l
  have v := planar_persists m h ℓ
  have w := planar_alg m h ℓ
  exact ⟨u,⟨r,k⟩,v,w,le_antisymm ((cartesian_count valid_planar).le.trans (six_upper m h l))
    (closed_six u l v w)⟩

#print axioms planar_real
end
end Three.RealPhase.Data.Frame
