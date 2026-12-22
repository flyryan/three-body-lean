import PatchReadout

/-! From an injective derivative in twelve Cartesian coordinates to eight independent measurements. -/
namespace Three.Patch
noncomputable section
open MvPolynomial RealPhase RealPhase.Data Filter Topology
variable {n : ℕ} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

def family (S : Set Snapshot) : Prop :=
  ∃ (g : U → W) (L : U →L[ℝ] W) (a : U),
    HasStrictFDerivAt g L a ∧ Function.Injective L ∧
    ∀ᶠ w in 𝓝 a, g w ∈ cartVars '' S

lemma independent (d : family S) :
    ∃ v : Fin 8 → CartesianRing, room S v := by
  obtain ⟨g,L,a,h,e,p⟩ := d
  obtain ⟨T,w⟩ := left L e
  have q := T.hasStrictFDerivAt.comp a h
  rw [w] at q
  refine ⟨linear T, T (g a), ?_⟩
  rw [← q.map_nhds_eq_of_equiv]
  change {x | T (g x) ∈ observeAt (linear T) '' S} ∈ 𝓝 a
  filter_upwards [p] with x hx
  obtain ⟨r,u,f⟩ := hx
  exact ⟨r,u,(formula T r).trans (congrArg T f)⟩

lemma injective {L : U →L[ℝ] W} {V : Type} [AddCommGroup V] [Module ℝ V]
    (T : W →ₗ[ℝ] V) (i : LinearIndependent ℝ (fun j => T (L (Pi.single j 1)))) :
    Function.Injective L := by
  apply (injective_iff_map_eq_zero L).mpr
  intro x e
  have v := congrArg T (congrArg L (expand x))
  simp only [map_sum,map_smul,e,map_zero] at v
  exact funext (Fintype.linearIndependent_iff.mp i x v)

end
end Three.Patch
