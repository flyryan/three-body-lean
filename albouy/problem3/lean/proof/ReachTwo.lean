import ReachPlane

/-! The comparison with two free velocities uses only polynomial equations on positions and lengths. -/
namespace Three.Reach
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {u : Triple} {e : V ℝ} {σ : Edge → ℝ} {J : V ℝ → Prop}


theorem planar (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (a : ∃ r∈S, area r≠0)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (n : ℓ≠0) (f : ∀ r∈S, Frame.inPlane ℓ r)
    (v : C ⊆ m.shell h ℓ) (l : m.Persists C) (w : lifted S≤lifted C) : C⊆S := by
  obtain ⟨U,i,_⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp p)
  have d : Ruler.At m h ℓ S (germAt U) := ⟨s,i⟩
  have b := genericPlane d (e:=ℓ) (fun r i => (Sphere.inPlane.mp (f r i)).1)
  have y : ∀ r∈C, Flat ℓ r.1.pair := by
    intro r j
    obtain ⟨_,q⟩ := landing d (comparison.mp w _ j) (v j).1
    exact represented q.coords b
  exact fun r j => Reach.ground s p c a k n f (v j) (comparison.mp w r j)
    (velocityPlane v y l _ j)

theorem two (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (c : m.algebraicOnEnergy h S) (u : m.Persists S)
    (k : (cartEquations S).height=(positionEquations S).height+4)
    (v : C ⊆ m.shell h ℓ) (l : m.Persists C) :
    C⊆S ↔ lifted S≤lifted C := by
  refine ⟨fun i => real (Set.image_mono i),fun w => ?_⟩
  have a := triangle_required s p u k
  by_cases n : ℓ=0
  · subst ℓ
    apply (Sphere.zero s p c a k v l).mpr
    rintro _ ⟨r,j,rfl⟩
    exact Reach.radius s p c a k (v j) (comparison.mp w r j)
  rcases (least_above_positions s p u a k.le).2 with ⟨_,i⟩|⟨_,t,_⟩|⟨_,_,i⟩
  · rw [entire s c i]
    exact v
  · exact False.elim (n t)
  exact Reach.planar s p c a k n (i n) v l w

end
end Three.Reach
