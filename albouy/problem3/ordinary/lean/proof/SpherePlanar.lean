import SphereRotor

/-! A fixed plane containing a preserved set of positions contains its velocities as well. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {N : V E} {e : V ℝ} {u : Triple} {κ : Link g (RingHom.id ℝ)}


lemma inPlane : Frame.inPlane e r ↔ Flat e r.1.pair ∧ Flat e r.2.pair := by
  change _ ↔ (e ⋆₃ (r.1.b-r.1.a)=0 ∧ e ⋆₃ (r.1.c-r.1.b)=0) ∧
    (e ⋆₃ (r.2.b-r.2.a)=0 ∧ e ⋆₃ (r.2.c-r.2.b)=0)
  rw [Frame.inPlane,dot_comm e (r.1.b-r.1.a),dot_comm e (r.1.c-r.1.b),
    dot_comm e (r.2.b-r.2.a),dot_comm e (r.2.c-r.2.b),and_assoc]

lemma Flat.constants (g : ℝ →+* E) (w : Flat e x) : Flat (g ∘ e) (g ∘ x) := by
  constructor
  · exact (map_dot g e (Ruler.x x)).symm.trans ((congrArg g w.1).trans (map_zero _))
  exact (map_dot g e (Ruler.y x)).symm.trans ((congrArg g w.2).trans (map_zero _))

lemma Flat.diff (i : Flat N U) (j : Flat N W) : Flat N (U-W) := by
  change N ⋆₃ (Ruler.x U-Ruler.x W)=0 ∧ N ⋆₃ (Ruler.y U-Ruler.y W)=0
  rw [dot_sub,dot_sub,i.1,i.2,j.1,j.2,sub_zero]
  exact ⟨rfl,rfl⟩

open Three.Frame Three.RealPhase.Data.Frame

lemma equations (s : S ⊆ m.shell h ℓ) (a : ∀ r∈S, Flat e r.1.pair) :
    Frame.dot e Xcol∈equationsOf S ∧ Frame.dot e Ycol∈equationsOf S := by
  constructor
  · rintro _ ⟨r,j,rfl⟩
    rw [read_dot (s j).1,(Tilt.read_pair (s j).1).1]
    exact (a r j).1
  rintro _ ⟨r,j,rfl⟩
  rw [read_dot (s j).1,(Tilt.read_pair (s j).1).2]
  exact (a r j).2

lemma velocityPlane (s : S ⊆ m.shell h ℓ) (a : ∀ r∈S, Flat e r.1.pair)
    (u : m.Persists S) : ∀ r∈S, Frame.inPlane e r := by
  have d := invariant_set (m:=m) (fun _ k => (s k).1) u
  obtain ⟨i,j⟩ := Sphere.equations s a
  have f (t : Edge) (b : Frame.dot e (edgeP t)∈equationsOf S) :
      Frame.dot e (edgeV t)∈equationsOf S := by
    have w := d _ b
    rw [Frame.dot,dif_dot m.law,m.dvec,zero_dot,zero_add,m.dpos] at w
    exact w
  intro r k
  apply (Frame.plane_columns (s k).1).mpr
  intro v h
  have g : Frame.dot e v∈equationsOf S := by
    simp only [columns,Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact i
    · exact j
    · exact f _ i
    exact f _ j
  exact g _ (Set.mem_image_of_mem _ k)

end
end Three.Sphere
