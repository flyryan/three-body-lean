module

public import ThreeBody.SevenVelocity

/-! # Nonzero angular momentum throughout a box of twenty-two physical inputs -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven

def close (x y : ℝ) := |x-y| ≤ 1/65536
def nearby (Q R : Bodies Space) : Prop :=
  ∀ i, close (Q.1 i) (R.1 i) ∧ close (Q.2.1 i) (R.2.1 i) ∧ close (Q.2.2 i) (R.2.2 i)

/-- The masses, G and all eighteen position and velocity coordinates
vary independently in closed intervals of radius 2⁻¹⁶ around the input. -/
structure Neighborhood (M : Masses) (Q V : Bodies Space) : Prop where
  a : close M.m₁ 3
  b : close M.m₂ 4
  c : close M.m₃ 5
  gravity : close M.G 1
  position : nearby Q initial
  velocity : nearby V (velocities 1)

lemma gap_close {x y a b : ℝ} (hx : close x a) (hy : close y b) :
    |(x-y)-(a-b)| ≤ 1/30000 := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  obtain ⟨h₃,h₄⟩ := abs_le.mp hy
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

def area (A B X Y : Space) :=
  (B 1-A 1)*(Y 2-X 2) - (Y 1-X 1)*(B 2-A 2)

lemma area_bound {A B X Y a b x y : Space}
    (hA : ∀ i, close (A i) (a i)) (hB : ∀ i, close (B i) (b i))
    (hX : ∀ i, close (X i) (x i)) (hY : ∀ i, close (Y i) (y i))
    (ha : |b 1-a 1| ≤ 4) (hb : |y 2-x 2| ≤ 3/1000)
    (hc : b 2-a 2 = 0) (hd : y 1-x 1 = 0) :
    area a b x y - 3/20000 ≤ area A B X Y := by
  have hy := gap_close (hB 1) (hA 1)
  have hv := gap_close (hY 2) (hX 2)
  have hw := gap_close (hY 1) (hX 1)
  have hz := gap_close (hB 2) (hA 2)
  rw [hd,sub_zero] at hw
  rw [hc,sub_zero] at hz
  have prod {u v e f : ℝ} (hp : |u| ≤ e) (hq : |v| ≤ f) : |u*v| ≤ e*f := by
    rw [abs_mul]
    exact mul_le_mul hp hq (abs_nonneg v) ((abs_nonneg _).trans hp)
  unfold area
  rw [hc,hd]
  linarith only [(abs_le.mp (prod hy hv)).1,(abs_le.mp (prod ha hv)).1,
    (abs_le.mp (prod hy hb)).1,(abs_le.mp (prod hw hz)).2]

def yz (M : Masses) (Q V : Bodies Space) :=
  M.angular Q V (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)

theorem yz_eq (M : Masses) (Q V : Bodies Space) :
    yz M Q V = M.m₁*M.m₂/M.total * area Q.1 Q.2.1 V.1 V.2.1 +
      M.m₂*M.m₃/M.total * area Q.2.1 Q.2.2 V.2.1 V.2.2 +
      M.m₁*M.m₃/M.total * area Q.1 Q.2.2 V.1 V.2.2 := by
  norm_num [yz,Masses.angular,Masses.relative,components,
    EuclideanSpace.inner_single_right,Real.inner_apply,area]
  ring

variable {M : Masses} {Q V : Bodies Space}

theorem Neighborhood.margin (h : Neighborhood M Q V) : 1/100 < yz M Q V := by
  have hab := area_bound (fun i => (h.position i).1) (fun i => (h.position i).2.1)
    (fun i => (h.velocity i).1) (fun i => (h.velocity i).2.1)
  have hbc := area_bound (fun i => (h.position i).2.1) (fun i => (h.position i).2.2)
    (fun i => (h.velocity i).2.1) (fun i => (h.velocity i).2.2)
  have hac := area_bound (fun i => (h.position i).1) (fun i => (h.position i).2.2)
    (fun i => (h.velocity i).1) (fun i => (h.velocity i).2.2)
  norm_num [initial,velocities,vector,area] at hab hbc hac
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp h.a
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp h.b
  obtain ⟨hc₁,hc₂⟩ := abs_le.mp h.c
  have hp : 19/20 ≤ M.m₁*M.m₂/M.total := by
    apply (le_div_iff₀ M.total_pos).mpr
    unfold Masses.total
    linarith only [ha₁,hb₁,ha₂,hb₂,hc₂,mul_nonneg
      (show 0 ≤ M.m₁-299/100 by linarith only [ha₁])
      (show 0 ≤ M.m₂-399/100 by linarith only [hb₁])]
  have hh : M.m₂*M.m₃/M.total ≤ 2 := by
    apply (div_le_iff₀ M.total_pos).mpr
    unfold Masses.total
    linarith only [ha₁,hb₁,hc₁,mul_le_mul (show M.m₂ ≤ 41/10 by linarith only [hb₂])
      (show M.m₃ ≤ 51/10 by linarith only [hc₂]) M.h₃.le (by norm_num)]
  have hj : M.m₁*M.m₃/M.total ≤ 2 := by
    apply (div_le_iff₀ M.total_pos).mpr
    unfold Masses.total
    linarith only [ha₁,hb₁,hc₁,mul_le_mul (show M.m₁ ≤ 31/10 by linarith only [ha₂])
      (show M.m₃ ≤ 51/10 by linarith only [hc₂]) M.h₃.le (by norm_num)]
  rw [yz_eq]
  unfold area
  linarith only [mul_le_mul hp hab (by norm_num) (div_pos (mul_pos M.h₁ M.h₂) M.total_pos).le,
    mul_le_mul_of_nonneg_left hbc (div_pos (mul_pos M.h₂ M.h₃) M.total_pos).le,
    mul_le_mul_of_nonneg_left hac (div_pos (mul_pos M.h₁ M.h₃) M.total_pos).le,hh,hj]

theorem Neighborhood.exclude (h : Neighborhood M Q V) :
    ¬ Sundman.EventuallyCollides M Q V :=
  Sundman.exclude_spin ((show 0 < yz M Q V from lt_trans (by norm_num) h.margin).ne')

end Seven

end ThreeBody
