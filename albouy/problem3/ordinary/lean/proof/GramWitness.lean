import GramData

/-! A proper, closed prime family stable under the rotations that fix
the angular vector has a measurable extra Gram equation. The proof
includes permanently collinear families. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open Symmetry Symmetry.Gram Restriction
variable {m : Data} {ℓ : V ℝ} {h : ℝ} {S T : Set Snapshot}

lemma triangle (m : Data) (h : ℝ) (ℓ : V ℝ) : ∃ r∈m.shell h ℓ, area r≠0 := by
  obtain ⟨_,u,_,p,k⟩ := m.shell_real h ℓ
  exact six_triangle (Set.Subset.refl _) p (by rw [k];norm_num) u

lemma point (s : S ⊆ m.shell h ℓ)
    (g : Agrees Shape.ring (equationsOf S) (equationsOf (m.shell h ℓ))) :
    ∃ r, coords.Point (equationsOf S) (observe (relative r)) := by
  by_contra n
  have l : normalXY ⋆₃ normalXY∈equationsOf S := by
    rintro _ ⟨r,k,rfl⟩
    have v := (s k).1
    have y : area r=0 := by
      by_contra t
      apply n
      refine ⟨r,read_scalar v,fun _ b => Family.vanishes k b,?_⟩
      change (observe (relative r) ∘ Xcol) ×₃ (observe (relative r) ∘ Ycol)≠0
      rw [←map_cross,show Xcol ×₃ Ycol=normalXY from rfl,read_area v]
      exact t
    rw [map_dot,read_area v,y,zero_dot]
  obtain ⟨r,a,t⟩ := triangle m h ℓ
  have w := g _ pair.det l _ (Set.mem_image_of_mem _ a)
  change observe (relative r) (normalXY ⋆₃ normalXY)=0 at w
  rw [map_dot,read_area a.1] at w
  exact (norm_positive t).ne' w

lemma strict (s : S ⊂ m.shell h ℓ) (b : m.algebraicOnEnergy h S) :
    equationsOf (m.shell h ℓ)<equationsOf S := by
  apply lt_of_le_not_ge (Family.antitone s.1)
  intro w
  apply s.2
  intro r k
  rw [←Family.equal s.1 b]
  exact ⟨k.1,w.trans (Family.vanishes k)⟩

theorem witness (s : T ⊂ m.shell h ℓ) (p : (cartEquations T).IsPrime)
    (b : m.algebraicOnEnergy h T)
    (v : ∀ ω, ω ×₃ ℓ=0 → ∃ D, m.Spin ω D ∧ Maintains D (equationsOf T)) :
    extra m h ℓ T := by
  apply (criterion s.1).mpr
  intro k
  obtain ⟨r,w⟩ := point s.1 k
  have j := (same_prime (Set.Subset.refl (m.shell h ℓ))).mp (m.shell_real h ℓ).2.2.2.1
  have q := (same_prime s.1).mp p
  have i := strict s b
  by_cases a : ℓ=0
  · refine Coordinates.full w q j i pair ?_ k
    intro y
    obtain ⟨_,u,z⟩ := v y (by rw [a,cross_zero])
    exact action u z
  obtain ⟨_,u,z⟩ := v ℓ (cross_self _)
  exact Coordinates.axial w q j i pair a (direction (level_below (Set.Subset.refl _))) (action u z) k

lemma mono (l : S ⊆ T) (v : extra m h ℓ T) : extra m h ℓ S := by
  obtain ⟨p,a,t⟩ := v
  exact ⟨p,fun _ r => a _ (l r),t⟩

#print axioms witness
end
end Three.RealPhase.Data.Shape
