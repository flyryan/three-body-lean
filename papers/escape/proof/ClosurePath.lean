import ClosureAdjust

/-! Small perturbations tend to the original physical state after energy correction. -/
namespace Three.Closure
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Incidence Curve Sphere MvPolynomial Filter Topology
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}
  {Q : Ideal CartesianRing} {d : ℕ} {W : Set (V ℝ)}
  {Z : Set Snapshot} {q₀ : State} {z u v₀ : Point}


def path (m : Data) (h : ℝ) (r : Snapshot) (z y : Point) (a : ℝ) :=
  adjust m h (r.1.pair+a • z) (r.2.pair+a • y)

lemma path_zero (i : r∈m.shell h 0) (z y : Point) : path m h r z y 0=relative r := by
  rw [path,adjust,zero_smul,zero_smul,add_zero,add_zero,normal_scale i,one_smul]
  rfl

lemma path_limit (i : r∈m.shell h 0) (z y : Point) :
    Tendsto (path m h r z y) (𝓝[≠] (0:ℝ)) (𝓝 (relative r)) := by
  have f : ContinuousAt (fun a : ℝ => factor m h (r.1.pair+a • z) (r.2.pair+a • y)) 0 :=
    (pot_cont m (r.1.admissible.mpr i.1.1) z).div
      (continuous_kin m h r.2.pair y) (positive i y).ne'
  have c : ContinuousAt (path m h r z y) 0 := by
    have p (u x : Point) : ContinuousAt (fun a : ℝ => u+a • x) 0 := by fun_prop
    exact (f.smul (p r.1.pair z)).prodMk (p r.2.pair y)
  have d := c.tendsto
  rw [path_zero i] at d
  exact tendsto_nhdsWithin_of_tendsto_nhds d

end
end Three.Closure
