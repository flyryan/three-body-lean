module

public import ThreeBody.CriticalInterval
public import ThreeBody.Scalene

/-! # The base-one family in CF in physical coordinates -/
@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace ThreeBody.Lobe
open Scalene (Plane xy)

def units : Masses := ⟨1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
def base (h : ℝ) : Bodies Plane := (xy 0 0,xy 1 0,xy (1/2) h)
def radius (h : ℝ) := Real.sqrt (1/2 + 2/3 * h^2)
def height (h : ℝ) := 2*h / Real.sqrt (3 + 4*h^2)
def low : ℝ := 13299/100000
def exampleHeight : ℝ := 133/1000

theorem triangle_of_pos {h : ℝ} (hp : 0 < h) : triangle (base h) := by
  simp only [triangle,Variational.independent,leftGap,rightGap,base,xy,
    ← real_inner_self_eq_norm_sq,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  nlinarith only [sq_pos_of_pos hp]

theorem physical_radius (h : ℝ) : Real.sqrt (units.spread (base h)) = radius h := by
  unfold radius Masses.spread Masses.relative
  congr 1
  simp only [units,Masses.total,base,xy,PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_succ]
  norm_num
  ring

theorem radius_pos (h : ℝ) : 0 < radius h := by
  unfold radius
  positivity

theorem radius_order {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : radius a < radius b := by
  apply Real.sqrt_lt_sqrt (by positivity)
  nlinarith only [sq_lt_sq' (by linarith : -b < a) h]

theorem height_order {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : height a < height b := by
  have hb := ha.trans_lt h
  unfold height
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have s : (2*a*Real.sqrt (3+4*b^2))^2 < (2*b*Real.sqrt (3+4*a^2))^2 := by
    rw [mul_pow,mul_pow (2*b),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    nlinarith only [sq_lt_sq' (by linarith : -b < a) h]
  exact lt_of_not_ge fun hn => s.not_ge (pow_le_pow_left₀ (by positivity) hn _)

theorem example_radius : radius exampleHeight ∈ Icc (71/100) (72/100) := by
  unfold radius exampleHeight
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [Real.sqrt_le_iff]
  norm_num

theorem example_direct (b : Plane) {e : ℝ} (he : 0 ≤ e) :
    ∃! V, V ∈ launches units (base exampleHeight) b e ∧
      direct units (base exampleHeight) b V :=
  one_direct units (triangle_of_pos (by norm_num [exampleHeight])) b he

/-- A larger height requires a strictly smaller transition energy when
the same scaled profile describes both triangles. -/
theorem height_transition {S : ℝ → ℝ → ℝ} {a b u v : ℝ}
    (H : Bounds S (height low)) (ha : 0 ≤ a) (hab : a < b) (hv : 0 ≤ v)
    (hu' : u * radius a ∈ band) (hv' : v * radius b ∈ band)
    (ea : H.top (u * radius a) = height a)
    (eb : H.top (v * radius b) = height b) : v < u := by
  apply H.earlier (radius_pos a) (radius_order ha hab).le hv hu' hv'
  rw [ea,eb]
  exact height_order ha hab

/-- Physical velocity triples, with the center velocity fixed, at height
133/1000. The program supplies scalar inequalities, and the application
to actual indirect solutions requires the stated correspondence. -/
theorem example_count {S : ℝ → ℝ → ℝ} {b : Plane} {lift : ℝ → ℝ → Bodies Plane}
    (H : Bounds S (height low))
    (C : Correspondence units (base exampleHeight) b S (height exampleHeight)
      (radius exampleHeight) lift)
    (P : Shots S (probe * radius exampleHeight) (height exampleHeight)) :
    ∃! c, c ∈ Ioo lower upper ∧ ∀ e, 0 ≤ e →
      (launches units (base exampleHeight) b e).Finite ∧
      (launches units (base exampleHeight) b e).ncard = total e c := by
  exact bracketed_count (triangle_of_pos (by norm_num [exampleHeight])) H
    (height_order (by norm_num [low]) (by norm_num [low,exampleHeight])).le C example_radius P

theorem concrete_counts {S : ℝ → ℝ → ℝ} {b : Plane} {lift : ℝ → ℝ → Bodies Plane}
    (H : Bounds S (height low))
    (C : Correspondence units (base exampleHeight) b S (height exampleHeight)
      (radius exampleHeight) lift)
    (P : Shots S (probe * radius exampleHeight) (height exampleHeight)) :
    (launches units (base exampleHeight) b (5/100)).ncard = 3 ∧
    (∃! c, 0 ≤ c ∧ (launches units (base exampleHeight) b c).ncard = 2) ∧
    (launches units (base exampleHeight) b (6/100)).ncard = 1 := by
  obtain ⟨c,⟨hc,hcount⟩,_⟩ := example_count H C P
  have l := endpoints.1.trans hc.1
  have r := hc.2.trans endpoints.2.2.2.1
  refine ⟨?_,⟨c, ⟨by linarith only [l],?_⟩,?_⟩,?_⟩
  · rw [(hcount _ (by norm_num : (0:ℝ) ≤ 5/100)).2,total,ite_eq_left l]
  · rw [(hcount c (by linarith only [l])).2]
    exact total_two.mpr rfl
  · rintro u ⟨hu,ht⟩
    exact total_two.mp ((hcount u hu).2.symm.trans ht)
  rw [(hcount _ (by norm_num : (0:ℝ) ≤ 6/100)).2,total,ite_eq_right r.not_gt,
    ite_eq_right r.ne']

end ThreeBody.Lobe
