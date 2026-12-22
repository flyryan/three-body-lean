import PhaseExclusionGram

/-! A nonzero angular vector and either fixed axis exclude equilateral motion. -/
namespace Three.PhaseExclusion
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ}


lemma norm_zero (z : x ⋆₃ x=0) : x=0 :=
  Classical.byContradiction fun n=>(Umbilic.pos n).ne' z

theorem unequal (s : r∈m.shell h ℓ) (l : ℓ≠0)
    (m₀ : twin m t=Jacobi.opposite m (Axial.right t)) (v : SpinAxis.Fixed t j r) :
    ¬IsoEqual.test r := by
  intro z
  have b:=angular_squared z t
  dsimp only at b
  apply l
  cases j
  · change B t r.1.pair ×₃ B t r.2.pair=0 at v
    rw [v,zero_dot,mul_zero] at b
    exact PhaseSector.both s m₀ v (norm_zero b)
  change Axial.H t r.1.pair ×₃ Axial.H t r.2.pair=0 at v
  rw [v,zero_dot] at b
  exact PhaseSector.both s m₀ (norm_zero ((mul_eq_zero.mp b.symm).resolve_left (by norm_num))) v

lemma multiple (l : ℓ≠0) (z : x ×₃ ℓ=0) : ∃ k:ℝ, x=k • ℓ :=
  Symmetry.Gram.Coordinates.proportional (by rw [cross_flip,z,neg_zero]) (Umbilic.pos l).ne'

theorem fixed (l : ℓ≠0) (z : Sector t j ℓ r) : SpinAxis.Fixed t j r := by
  obtain ⟨_,e⟩:=multiple l z.1.1
  obtain ⟨_,f⟩:=multiple l z.2.1
  rw [SpinAxis.Fixed,e,f,scaled_cross,cross_scaled,cross_self,smul_zero,smul_zero]

end
end Three.PhaseExclusion
