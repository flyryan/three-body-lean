module

public import Harbor.Means

@[expose] public section
noncomputable section
namespace Harbor
open Set Filter Topology Four Tilt
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
structure Survey (q : ℝ→Row ι ℝ) (x y z : ℝ→V ℝ) (X : V ℝ) : Prop extends Arc q x y z where
  limit : Tendsto (fun t=>t⁻¹ • x t) atTop (𝓝 X)
  speed : Tendsto y atTop (𝓝 X)
  accel : ∃ A, Tendsto (fun t=>t^2 • z t) atTop (𝓝 A)

lemma Survey.drop (a : Survey q x y z X) :
    Tendsto (fun t=>t • z t) atTop (𝓝 0) := by
  obtain ⟨A,f⟩ := a.accel
  have e : Tendsto (fun t:ℝ=>t⁻¹ • (t^2 • z t)) atTop (𝓝 ((0:ℝ) • A)) :=
    (tendsto_inv_atTop_zero (𝕜:=ℝ)).smul f
  rw [zero_smul] at e
  refine e.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t p
  rw [smul_smul,inv_mul_eq_div]
  congr 1
  field_simp

lemma Exterior.survey [Fintype ι] (r : Exterior m I q v u) (i j : ι) :
    Survey q (group m u i j q) (group m u i j v) (group m u i j (acc m q)) (u j-u i) where
  toArc := r.group_arc i j
  limit := by simpa only [group,smul_sub] using (r.inertial j).sub (r.inertial i)
  speed := (r.cloud j).sub (r.cloud i)
  accel := by
    exact ⟨_,by simpa only [group,smul_sub] using (r.rate j).sub (r.rate i)⟩

lemma to_cross (a : Tendsto x atTop (𝓝 X)) (b : Tendsto y atTop (𝓝 Y)) :
    Tendsto (fun t=>x t ⨯₃ y t) atTop (𝓝 (X ⨯₃ Y)) := by
  have e (j k : Idx) := ((tendsto_pi_nhds.mp a j).mul (tendsto_pi_nhds.mp b k)).sub
    ((tendsto_pi_nhds.mp a k).mul (tendsto_pi_nhds.mp b j))
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact e 1 2
  · exact e 2 0
  · exact e 0 1

end Harbor
