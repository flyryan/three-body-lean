import FrameSharp

/-! The entire family of planes through a coordinate axis has
height five on the zero angular momentum level. -/
namespace Three.RealPhase.Data.Frame
noncomputable section
open Set MvPolynomial
variable {m : Data} {h : ℝ} {r : Snapshot}

def axial (m : Data) (h : ℝ) := {r∈m.shell h 0 | inAxisPlane r}
lemma axial_valid : ∀ r∈axial m h, m.Valid r := fun _ k => k.1.1

lemma axis_in : inAxisPlane r ↔ ∃ c d : ℝ, (c≠0 ∨ d≠0) ∧ inPlane ![0,c,d] r := by
  simp only [inAxisPlane,Set.forall_mem_insert,Set.forall_mem_singleton,inPlane,dot3]
  simp [mul_comm]

lemma axis_iff (k : m.Valid r) : inAxisPlane r ↔ aligned (relative r) := by
  refine ⟨?_,axis_at k⟩
  intro e v j w l
  obtain ⟨c,d,t,g⟩ := axis_in.mp e
  let φ := observe (relative r)
  have a (u) (b : u∈columns) : c * φ (u 1)+d * φ (u 2)=0 := by
    have y := (plane_columns k).mp g _ b
    rw [read_dot k] at y
    simpa [dot3,φ] using y
  change φ (projected v w)=0
  rw [projected,map_sub,map_mul,map_mul]
  rcases t with t|t
  · apply mul_left_cancel₀ t
    linear_combination φ (w 2)*a v j - φ (v 2)*a w l
  · apply mul_left_cancel₀ t
    linear_combination φ (v 1)*a w l - φ (w 1)*a v j

lemma axial_exact (m : Data) (h : ℝ) :
    Zeros (equationsOf (axial m h))=relative '' axial m h := by
  apply exact_locus axial_valid
  intro r k
  refine ⟨fun g => ⟨(level_zero k).mp ((level_below (h:=h) (ℓ:=0)
    (show axial m h⊆m.shell h 0 from fun _ e => e.1)).trans g),(axis_iff k).mpr ?_⟩,
      fun t _ v => v _ (Set.mem_image_of_mem _ t)⟩
  intro v j w l
  have a : projected v w∈equationsOf (axial m h) := by
    rintro _ ⟨p,y,rfl⟩
    exact (axis_iff y.1.1).mp y.2 v j w l
  exact g a

lemma plane_zero (k : m.Valid r) (n : V ℝ) :
    inPlane n r ↔ relative r∈Zeros (planeIdeal n) := by
  change _ ↔ regular (relative r) ∧ planeIdeal n ≤ RingHom.ker (observe (relative r))
  rw [and_iff_right (show regular (relative r) from r.1.admissible.mpr k.1),
    planeIdeal,Ideal.span_le,Set.image_subset_iff]
  exact plane_columns k

lemma axial_persists (m : Data) (h : ℝ) : m.Persists (axial m h) := by
  intro I p v w s t i j r
  have b := (m.shell_real h 0).2.1 w i j r.1
  obtain ⟨c,d,e,a⟩ := axis_in.mp r.2
  have u := (plane_zero r.1.1 _).mp a
  exact ⟨b,axis_in.mpr ⟨c,d,e,(plane_zero b.1 _).mpr
    (propagation (plane_stable m _) w.project i j u)⟩⟩

lemma axial_proper (m : Data) (h : ℝ) : axial m h ⊂ m.shell h 0 := by
  refine ⟨fun _ k => k.1,fun e => ?_⟩
  have n (a : Fin 3) : (unit a : V ℝ)≠0 := by
    intro t
    have y := congrFun t a
    simp [unit] at y
  let A : Axes 0 :=
    ⟨unit 1,unit 2,n _,n _,by simp [unit],dot_zero _,dot_zero _,fun g => (g rfl).elim⟩
  obtain ⟨s,k⟩ := feasible m h A
  obtain ⟨r,g⟩ := k.lift
  have z := (axis_iff g.shell.1).mp (e g.shell).2 Xcol (by simp [columns,Xcol])
    Ycol (by simp [columns,Ycol])
  have x (i) : observe (relative r) (Xcol i)=(s • A.i) i := congrFun g.rx i
  have y (i) : observe (relative r) (Ycol i)=A.j i := congrFun g.ry i
  rw [projected,map_sub,map_mul,map_mul,x,x,y,y] at z
  simp [A,unit] at z
  exact k.nx (by rw [z,zero_smul])

theorem axial_real (m : Data) (h : ℝ) :
    axial m h ⊂ m.shell h 0 ∧ (axial m h).Nonempty ∧ m.Persists (axial m h) ∧
    m.algebraicOnEnergy h (axial m h) ∧ (cartEquations (axial m h)).height=5 := by
  obtain ⟨S,k⟩ := m.axis_branch h
  have u : S ⊆ axial m h :=
    fun r g => ⟨⟨k.valid _ g,k.energy _ g,k.angular _ g⟩,k.plane r g⟩
  have sub : cartEquations (axial m h)≤cartEquations S := fun _ a _ t => a _ (u t)
  have z := axial_proper m h
  have a := exact_on_energy axial_valid (h:=h) (fun _ e => e.1.2.1) (axial_exact m h)
  exact ⟨z,(has_snapshot k.component.1.1).mono u,axial_persists m h,a,
    le_antisymm ((Ideal.height_mono sub).trans ((cartesian_count k.valid).trans k.height).le)
      (extra_five z.1 (extra_of_closed z a))⟩

#print axioms axial_real
end
end Three.RealPhase.Data.Frame
