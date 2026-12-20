import SphereGround

/-! Two free velocity coordinates force maximality above the actual set of positions. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {E : Type} [Field E] {φ : Phase →+* E} {Z D F : E → E}
  {g : ℝ →+* E} {Q U V₁ W A : Idx → E} {a b : E}
  {N : V E} {e : V ℝ} {u : Triple} {κ : Link g (RingHom.id ℝ)}


theorem planar_maximal (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (a : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (n : e≠0) (f : ∀ r∈S, Frame.inPlane e r)
    (v : C ⊆ m.shell h ℓ) (l : m.Persists C) :
    C ⊆ S ↔ Place.positions C ⊆ Place.positions S := by
  refine ⟨fun i => Set.image_mono i,fun y => ?_⟩
  have w : ∀ r∈C, Flat e r.1.pair := by
    intro r i
    obtain ⟨_,j⟩ := present y i
    exact (Sphere.inPlane.mp (f _ j)).1
  intro r j
  obtain ⟨_,i⟩ := present y j
  exact ground s p c a k n f i (v j) (velocityPlane v w l r j)

lemma entire (s : S ⊆ m.shell h ℓ) (c : m.algebraicOnEnergy h S)
    (f : cartEquations S=cartEquations (m.shell h ℓ)) : S=m.shell h ℓ := by
  refine Set.Subset.antisymm s (fun r j => ?_)
  obtain ⟨_,F,G⟩ := c
  refine (G r j.1).mpr ⟨j.2.1,fun i => ?_⟩
  have z : F i∈cartEquations S := fun _ a => ((G _ (s a).1).mp a).2 i
  rw [f] at z
  exact z _ j

theorem maximal (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : C ⊆ m.shell h ℓ) (l : m.Persists C) :
    C ⊆ S ↔ Place.positions C ⊆ Place.positions S := by
  have a := triangle_required s p u k
  by_cases b : ℓ=0
  · subst ℓ
    exact Sphere.zero s p c a k v l
  rcases (least_above_positions s p u a k.le).2 with ⟨_,f⟩|⟨_,z,_⟩|⟨_,_,f⟩
  · rw [entire s c f]
    exact iff_of_true v (Set.image_mono v)
  · exact False.elim (b z)
  exact planar_maximal s p c a k b (f b) v l

end
end Three.Sphere
