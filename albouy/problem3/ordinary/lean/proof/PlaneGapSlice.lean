import PlaneGapComponents

/-! A specified plane may carry any compatible angular momentum. -/
namespace Three.PlaneGap
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot} {P : Ideal CartesianRing}


variable {n : V ℝ}
def compatible (n ℓ : V ℝ) := n ≠ 0 ∧ n ×₃ ℓ = 0
def slice (m : Data) (h : ℝ) (ℓ n : V ℝ) :=
  {r ∈ m.shell h ℓ | inPlane n r}

lemma compatible.of_point (j : n ≠ 0) (u : r ∈ slice m h ℓ n) : compatible n ℓ :=
  ⟨j,SpanSpace.normal_spin u.1 u.2⟩

lemma spinning (m : Data) (h : ℝ) (a : compatible n ℓ) (l : ℓ ≠ 0) :
    slice m h ℓ n = planar m h ℓ := by
  obtain ⟨i,x⟩ := tilt_real a.1 a.2
  obtain ⟨j,y⟩ := tilt_real l (show ℓ ×₃ n = 0 by rw [cross_flip,a.2,neg_zero])
  apply Set.Subset.antisymm
  · intro r u
    refine ⟨u.1,?_⟩
    rw [x]
    exact SpanSpace.scaled u.2 i
  intro r u
  refine ⟨u.1,?_⟩
  rw [y]
  exact SpanSpace.scaled u.2 j

theorem properties (m : Data) (h : ℝ) (a : compatible n ℓ) :
    m.Persists (slice m h ℓ n) ∧ m.algebraicOnEnergy h (slice m h ℓ n) ∧
    (cartEquations (slice m h ℓ n)).IsPrime ∧ (cartEquations (slice m h ℓ n)).height = 6 ∧
    (equationsOf (slice m h ℓ n)).IsPrime ∧ (equationsOf (slice m h ℓ n)).height = 6 := by
  by_cases l : ℓ = 0
  · subst ℓ
    exact ChoosePlane.properties m h a.1
  rw [spinning m h a l]
  obtain ⟨k,_,u,c,t⟩ := planar_real m h l
  have p := prime m h l
  exact ⟨u,c,p,t,(same_prime k.1).mp p,
    (cartesian_count (m:=m) (S:=planar m h ℓ) (fun _ v => v.1.1)).symm.trans t⟩

end
end Three.PlaneGap
