import PlaneRead

/-! The four relative columns all lie in a plane through the first axis.
All minors, including ones with velocities, continue to vanish at collinearity. -/
namespace Three.RealPhase.Data
noncomputable section
def columns : Set (V Phase) := {edgeP .x,edgeP .y,edgeV .x,edgeV .y}
def projected (a b : V Phase) := a 1*b 2-a 2*b 1
def aligned (s : State) := ∀ a∈columns, ∀ b∈columns, observe s (projected a b)=0
def axisWitness (m : Data) (h : ℝ) := {s | s∈m.planeWitness h ∧ aligned s}
def inAxisPlane (r : Snapshot) : Prop :=
  ∃ c d : ℝ, (c≠0 ∨ d≠0) ∧
    ∀ v ∈ ({r.1.b-r.1.a,r.1.c-r.1.b,r.2.b-r.2.a,r.2.c-r.2.b} : Set (V ℝ)), c*v 1+d*v 2=0

lemma axis_at {m : Data} {r : Snapshot} (k : m.Valid r) (l : aligned (relative r)) :
    inAxisPlane r := by
  let φ := observe (relative r)
  have col (v) (e : v∈({r.1.b-r.1.a,r.1.c-r.1.b,r.2.b-r.2.a,r.2.c-r.2.b} : Set (V ℝ))) :
      ∃ a∈columns, φ ∘ a=v := by
    have eq : φ=atState (r.1.admissible.mpr k.1) r.2.pair := sample_eq _ _
    rw [eq]
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at e
    rcases e with rfl|rfl|rfl|rfl
    · exact ⟨edgeP .x,by simp [columns],(at_q _ _ _).trans r.1.ex⟩
    · exact ⟨edgeP .y,by simp [columns],(at_q _ _ _).trans r.1.ey⟩
    · exact ⟨edgeV .x,by simp [columns],(at_v _ _ _).trans r.2.ex⟩
    · exact ⟨edgeV .y,by simp [columns],(at_v _ _ _).trans r.2.ey⟩
  by_cases t : ∃ a∈columns, φ (a 1)≠0 ∨ φ (a 2)≠0
  · obtain ⟨a,u,n⟩ := t
    refine ⟨-φ (a 2),φ (a 1),Or.symm (n.imp id (fun e => neg_ne_zero.mpr e)),?_⟩
    intro v hv
    obtain ⟨b,w,rfl⟩ := col v hv
    have p : φ (projected a b)=0 := l a u b w
    rw [projected,map_sub,map_mul,map_mul] at p
    simp only [Function.comp_apply]
    linear_combination p
  · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
    intro v hv
    obtain ⟨b,w,rfl⟩ := col v hv
    rw [zero_mul,add_zero,one_mul]
    exact Classical.byContradiction fun e => t ⟨b,w,Or.inl e⟩

namespace Plane
variable {m : Data} {h : ℝ} {z : Params}
lemma Accept.aligned_at (k : Accept m h z) (t : ℝ) :
    aligned (relative (launch m z t)) := by
  let φ := atLaunch m z t
  have pr (a) (u : a∈columns) : z 1*φ (a 2)=z 2*φ (a 1) := by
    change z 1*(atLaunch m z t ∘ a) 2=z 2*(atLaunch m z t ∘ a) 1
    have n := k.x1.ne'
    simp only [columns,Set.mem_insert_iff,Set.mem_singleton_iff] at u
    rcases u with rfl|rfl|rfl|rfl
    · rw [k.read_x];simp [x];ring
    · rw [k.read_y];simp [y];field_simp
    · rw [k.read_u];simp [launchV,p,q,b,y];field_simp
    · rw [k.read_w];simp [launchV,p,q,b,y];field_simp
  intro a u b w
  change φ (projected a b)=0
  rw [projected,map_sub,map_mul,map_mul]
  apply mul_left_cancel₀ k.x1.ne'
  linear_combination φ (a 1)*pr b w-φ (b 1)*pr a u

lemma axis_free (m : Data) (h : ℝ) : realizes m.planeParams (m.axisWitness h) := by
  intro f nf
  by_contra! bad
  apply nf
  apply independent m h
  intro z a
  obtain ⟨t,r⟩ := a.witness
  rw [←a.eval_params t]
  exact bad _ ⟨r,a.aligned_at t⟩

end Plane
end
end Three.RealPhase.Data
