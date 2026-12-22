import ImpulseSpanBand

/-! Checking both input geometries and an interior rejection of the squared test. -/
namespace Three.ImpulseSpan
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge ImpulseSieve
variable {q v : Point} {e f : Edge} {m : Data} {u : ℝ}

/-- The first shape is 6, 5, 5 and the second is 6, 8, 10 in edge order
12, 23, 13. Here we name the rank hypotheses at the two inputs. -/
theorem both (m : Data) :
    Eligible m (points 1,speeds) ∧ Eligible m (points 2,speeds) :=
  ⟨eligible m (by norm_num),eligible m (by norm_num)⟩

lemma gap_eq (u : ℝ) :
    gap (points u) speeds .x .y =
      36 * (11/4 * (-(3/2)*(u+6))^2) - (-(11/4)*(7*u-6))^2 * (2*9^2) := by
  obtain ⟨p,r,_⟩ := skews u
  obtain ⟨a,b,_⟩ := areas u
  obtain ⟨x,y,_⟩ := speed_values
  let f := fun e => skew (points u) speeds e
  let g := fun e => speed speeds e * (area (points u) speeds e)^2
  change (f .x)^2 * g .y - (f .y)^2 * g .x = _
  dsimp only [f,g]
  rw [p,r,x,y,a,b]
  norm_num

/-- The unsigned polynomial test really can miss an interior point, even
though the rank hypotheses hold for all masses along the whole interval. -/
theorem missed :
    ∃ u : ℝ, u ∈ Set.Ioo (1:ℝ) 2 ∧ ¬Pass (points u) speeds ∧
      ∀ m : Data, Eligible m (points u,speeds) := by
  let g := fun u => gap (points u) speeds .x .y
  have ct : Continuous g := by
    simp only [g,gap_eq]
    fun_prop
  have a : 0 < g 1 := by dsimp [g]; rw [gap_eq]; norm_num
  have b : g 2 < 0 := by dsimp [g]; rw [gap_eq]; norm_num
  obtain ⟨u,h,e⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)≤2) ct.continuousOn
    (show 0∈Set.Icc (g 2) (g 1) from ⟨b.le,a.le⟩)
  have t : 1 < u := lt_of_le_of_ne h.1 (fun h' => a.ne' ((congrArg g h').trans e))
  have r : u < 2 := lt_of_le_of_ne h.2 (fun h' => b.ne ((congrArg g h'.symm).trans e))
  exact ⟨u,⟨t,r⟩,fun z => z.some_gap .x .y (by decide) e,fun m => eligible m (by linarith)⟩

end
end Three.ImpulseSpan
