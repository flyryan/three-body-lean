import SpanSpaceInclusion

/-! On a level with nonzero angular momentum saturation forces either the whole level or its fixed planar part. -/
namespace Three.SpanSpace
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place Sphere
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S C : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}


theorem persists (s : S ⊆ m.shell h ℓ) (a : saturated m h ℓ S) : m.Persists S := by
  intro I q v b i j k g z
  have w := Trace.contains_arc b k (Trace.holds (p:=q) (v:=v) g)
  exact a _ z _ (Trace.level (s z) w) (fun _ n => Trace.keep_plane (s z).1 n _ w)

lemma normal_spin (b : r∈m.shell h ℓ) (k : Frame.inPlane n r) : n ×₃ ℓ=0 := by
  have i := Sphere.inPlane.mp k
  have e := Sphere.flatSpin m (RingHom.id ℝ) i.1 i.2
  rw [Sphere.levelSpin b,cross_scaled] at e
  exact (smul_eq_zero.mp e).resolve_left m.mass_pos.ne'

lemma under_planar (g : ℓ≠0) (b : r∈m.shell h ℓ) (a : Frame.inPlane ℓ r₀) : below r r₀ := by
  intro n i
  have k : ℓ ×₃ n=0 := by rw [cross_flip,normal_spin b i,neg_zero]
  obtain ⟨c,e⟩ := tilt_real g k
  rw [e]
  exact scaled a c

theorem angular (s : S ⊆ m.shell h ℓ) (g : ℓ≠0)
    (z : S.Nonempty) (a : saturated m h ℓ S) :
    S=m.shell h ℓ ∨ S=Frame.planar m h ℓ := by
  by_cases f : ∀ r∈S, Frame.inPlane ℓ r
  · obtain ⟨r,t⟩ := z
    exact Or.inr (Set.Subset.antisymm (fun r i => ⟨s i,f r i⟩)
      (fun x i => a r t x i.1 (under_planar g (s t) i.2)))
  push Not at f
  obtain ⟨r,t,v⟩ := f
  refine Or.inl (Set.Subset.antisymm s (fun x b => a r t x b ?_))
  intro n i
  by_cases e : n=0
  · subst n
    exact columns.mpr (fun _ => dot_zero _)
  obtain ⟨c,j⟩ := tilt_real e (normal_spin (s t) i)
  exact False.elim (v (j.symm ▸ scaled i c))

end
end Three.SpanSpace
