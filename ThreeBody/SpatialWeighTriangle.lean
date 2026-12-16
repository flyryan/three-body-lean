module

public import ThreeBody.SpatialWeighBack

/-! # Realizing every valid triple of lengths at a regular snapshot -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


abbrev List3 := ℝ × ℝ × ℝ

variable {r α β : List3}

def Positive (m : List3) := 0 < m.1 ∧ 0 < m.2.1 ∧ 0 < m.2.2

def Admissible (r : List3) :=
  Positive r ∧ r.1 < r.2.1+r.2.2 ∧ r.2.1 < r.2.2+r.1 ∧ r.2.2 < r.1+r.2.1 ∧
    ¬ (r.1=r.2.1 ∧ r.2.1=r.2.2)

lemma Admissible.squared (hr : Admissible r) :
    ¬(r.1^2 = r.2.1^2 ∧ r.2.1^2 = r.2.2^2) := by
  obtain ⟨⟨hx,hy,hz⟩,_,_,_,hne⟩ := hr
  rwa [sq_eq_sq₀ hx.le hy.le,sq_eq_sq₀ hy.le hz.le]

lemma Admissible.area (hr : Admissible r) :
    0 < Weighing.area (r.1^2) (r.2.1^2) (r.2.2^2) := by
  obtain ⟨⟨hx,hy,hz⟩,ha,hb,hc,_⟩ := hr
  have id (x y z : ℝ) : Weighing.area (x^2) (y^2) (z^2) =
      (x+y+z)*(y+z-x)*(z+x-y)*(x+y-z) := by unfold Weighing.area; ring
  rw [id]
  exact mul_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr ha)) (sub_pos.mpr hb))
    (sub_pos.mpr hc)

lemma Admissible.weight (hr : Admissible r) :
    0 < Weighing.weight (r.1^2) (r.2.1^2) (r.2.2^2) :=
  weight_pos (sq_pos_of_pos hr.1.1) (sq_pos_of_pos hr.1.2.1) (sq_pos_of_pos hr.1.2.2)
    hr.squared

lemma Admissible.geometry (hr : Admissible r) (hp : distances P = r) :
    Strict P ∧ ¬Equilateral P := by
  have hx : ‖a P‖ = r.1 := congrArg Prod.fst hp
  have hy : ‖b P‖ = r.2.1 := congrArg (fun y => y.2.1) hp
  have hz : ‖c P‖ = r.2.2 := congrArg (fun y => y.2.2) hp
  change Strict P ∧ ¬(‖a P‖^2=‖b P‖^2 ∧ ‖b P‖^2=‖c P‖^2)
  rw [Strict,hx,hy,hz]
  exact ⟨⟨hr.2.1,hr.2.2.1,hr.2.2.2.1⟩,hr.squared⟩

theorem Admissible.triangle (hr : Admissible r) : ∃ P, distances P = r := by
  obtain ⟨a₀,b₀,c₀⟩ := r
  have hp := hr.area
  obtain ⟨⟨ha,hb,hc⟩,_,_,_,_⟩ := hr
  dsimp only at ha hb hc hp
  let x := (a₀^2+c₀^2-b₀^2)/(2*a₀)
  let y := Real.sqrt (c₀^2-x^2)
  have h₀ : 2*a₀*x = a₀^2+c₀^2-b₀^2 := mul_div_cancel₀ _ (by positivity)
  have h₁ : 0 < c₀^2-x^2 := by
    have he : 4*a₀^2*(c₀^2-x^2) = Weighing.area (a₀^2) (b₀^2) (c₀^2) := by
      unfold Weighing.area
      linear_combination -(2*a₀*x+(a₀^2+c₀^2-b₀^2))*h₀
    exact pos_of_mul_pos_right (he.symm ▸ hp) (by positivity)
  have h₂ : y^2 = c₀^2-x^2 := Real.sq_sqrt h₁.le
  refine ⟨(0,!₂[a₀,0,0],!₂[x,y,0]),Prod.ext ?_ (Prod.ext ?_ ?_)⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) ha.le).mp
    norm_num [distances,norm3]
  · apply (sq_eq_sq₀ (norm_nonneg _) hb.le).mp
    norm_num [distances,norm3,h₂]
    linarith
  · apply (sq_eq_sq₀ (norm_nonneg _) hc.le).mp
    norm_num [distances,norm3,h₂]

end ThreeBody.Space.Weighing
