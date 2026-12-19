import FrameLevel

/-! The two additional position equations cut out the physical
plane family in a generic noncollinear chart. There is no blanket
claim at collinear configurations, where the velocities also matter. -/
namespace Three.RealPhase.Data.Frame
noncomputable section
open MvPolynomial

variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r : Snapshot}
def six (m : Data) (h : ℝ) (ℓ : V ℝ) :=
  insert (dot ℓ Xcol) (insert (dot ℓ Ycol) (levelSet m h ℓ))

lemma plane_columns (k : m.Valid r) :
    inPlane ℓ r ↔ ∀ v∈columns, observe (relative r) (dot ℓ v)=0 := by
  let φ := observe (relative r)
  have eq : φ=atState (r.1.admissible.mpr k.1) r.2.pair := sample_eq _ _
  have q (v) : φ (dot ℓ v)=(φ ∘ v) ⋆₃ ℓ := (read_dot k v ℓ).trans (dot_comm _ _)
  change _ ↔ ∀ v∈columns, φ (dot ℓ v)=0
  simp only [columns,Set.forall_mem_insert,Set.forall_mem_singleton,q]
  simp only [eq,at_q,at_v,Triple.ex,Triple.ey]
  rfl

lemma sub_six (m : Data) (h : ℝ) (ℓ : V ℝ) :
    six m h ℓ ⊆ (equationsOf (planar m h ℓ) : Set Phase) := by
  have g : levelSet m h ℓ ⊆ (equationsOf (planar m h ℓ) : Set Phase) :=
    Ideal.span_le.mp (level_below (m:=m) (h:=h) (ℓ:=ℓ) (fun _ k => k.1))
  have u (v) (k : v∈columns) : dot ℓ v∈equationsOf (planar m h ℓ) := by
    rintro _ ⟨r,e,rfl⟩
    exact (plane_columns e.1.1).mp e.2 v k
  exact Set.insert_subset (u _ (by simp [Xcol,columns]))
    (Set.insert_subset (u _ (by simp [Ycol,columns])) g)

lemma read_fix {F : Type} [Field F] {j : Phase →+* F} {Z : Phase → F}
    (d : Rule j Z) (c : ∀ r, Z (sc r)=0) {v : V Phase} (A : Axes ℓ) (l : ℓ≠0)
    (i : Z (dot A.i v)=0) (b : Z (dot A.j v)=0) (a : Z (dot ℓ v)=0) : Z ∘ v=0 := by
  let f := j.comp sc
  have h : ((f ∘ A.i) ×₃ (f ∘ A.j)) ⋆₃ (f ∘ ℓ)≠0 := by
    rw [←map_cross,←map_dot]
    exact (map_ne_zero_iff _ f.injective).mpr (A.basis l)
  have step (x : V ℝ) (g : Z (dot x v)=0) : (f ∘ x) ⋆₃ (Z ∘ v)=0 := by
    rw [dot,d.dot3d,show Z ∘ (sc ∘ x)=0 from funext fun _ => c _,zero_dot,zero_add] at g
    exact g
  exact perp_zero h (step _ i) (step _ b) (step _ a)

lemma flat_reads (m : Data) (h : ℝ) (A : Axes ℓ) (l : ℓ≠0) :
    reads m (flat m A) (six m h ℓ) := by
  intro F _ j Z d c r g
  exact ⟨read_fix d c A l (r 0) (r 1) (g _ (Set.mem_insert _ _)),
    read_fix d c A l (r 2) (r 3) (g _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),r 4,r 5⟩

lemma six_upper (m : Data) (h : ℝ) (l : ℓ≠0) :
    (equationsOf (planar m h ℓ)).height≤6 := by
  obtain ⟨A⟩ := axes ℓ
  have u : levelSet m h ℓ ⊆ six m h ℓ :=
    fun _ k => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ k)
  have a : planar m h ℓ ⊆ m.shell h ℓ := fun _ k => k.1
  obtain ⟨P,p,e⟩ := bound a (sub_six m h ℓ) u (flat_reads m h A l) (flat_open A m h)
  let := phase_noetherian
  have c : (six m h ℓ).encard≤6 :=
    le_trans (Set.encard_insert_le _ _) (add_le_add_left
       (le_trans (Set.encard_insert_le _ _) (add_le_add_left (m.joint_count h ℓ) _)) _)
  exact (Ideal.height_mono e).trans ((Ideal.height_le_encard_of_mem_minimalPrimes_span p).trans c)

lemma six_proper (m : Data) (h : ℝ) (l : ℓ≠0) : planar m h ℓ ⊂ m.shell h ℓ := by
  refine ⟨fun _ k => k.1,fun g => ?_⟩
  let f : Poly ℝ := (C ∘ ℓ) ⋆₃ coords .x
  have n : f≠0 := by
    intro e
    have t := congrArg (eval (pack ℓ 0)) e
    rw [map_zero,show f=(C ∘ ℓ) ⋆₃ coords .x from rfl,map_dot,
      show eval (pack ℓ 0) ∘ (C ∘ ℓ)=ℓ from funext fun _ => eval_C _,
      show eval (pack ℓ 0) ∘ coords .x=ℓ from funext fun _ => at_x _ _] at t
    exact (norm_positive l).ne' t
  have nx : pos f≠0 := fun e => n (pos_inj (show positions f=positions 0 by
    rw [map_zero];exact congrArg Subtype.val e))
  have z : C (pos f)=dot ℓ Xcol := by
    unfold f
    rw [map_dot,map_dot]
    rfl
  have d := (shell_horizontal (m.shell_minimal h ℓ)).2 _ nx
  apply d
  rw [z]
  rintro _ ⟨r,t,rfl⟩
  exact (plane_columns t.1).mp (g t).2 _ (by simp [columns,Xcol])

#print axioms six_upper
#print axioms six_proper
end
end Three.RealPhase.Data.Frame
