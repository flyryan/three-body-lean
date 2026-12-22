import ChoosePlaneFinal

/-! A preserved prime of height six inside a spinning plane is the whole planar level. -/
namespace Three.PlaneGap
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {P : Ideal CartesianRing}


lemma level (s : S ⊆ planar m h ℓ) : S ⊆ m.shell h ℓ := fun _ k => (s k).1

lemma fixed (s : S ⊆ planar m h ℓ) (l : ℓ ≠ 0) : onePlane S :=
  ⟨ℓ,l,fun _ k => (s k).2⟩

lemma saturated (s : S ⊆ planar m h ℓ) (l : ℓ ≠ 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S)
    (k : (cartEquations S).height = (positionEquations S).height + 4) :
    S = planar m h ℓ := by
  rcases (SpanSpace.nonzero_iff (level s) p c l).mp ⟨u,k⟩ with a|a
  · rw [a] at s
    exact ((six_proper m h l).2 s).elim
  exact a

theorem six (s : S ⊆ planar m h ℓ) (l : ℓ ≠ 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) (c : m.algebraicOnEnergy h S) (k : (cartEquations S).height ≤ 6) :
    S = planar m h ℓ := by
  have i := level s
  have a := fixed s l
  have d := le_antisymm (Tilt.at_most_two i p k u) (Tilt.rank i p a)
  apply saturated s l p u c
  rw [d,le_antisymm k (fixed_lower i p a)]
  norm_num

end
end Three.PlaneGap
