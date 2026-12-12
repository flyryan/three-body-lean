module

public import ThreeBody.SevenAccuracy
public import ThreeBody.SevenBisect

/-! # An accuracy guarantee for each of seven certified brackets -/
@[expose] public section
noncomputable section
open Set Filter
open scoped RealInnerProductSpace Topology
namespace ThreeBody
open Euler (Path)
namespace Seven.Plan
variable {n : ℕ} {p : ℝ → ℝ × ℝ} {d g k f : ℝ → ℝ} {a b m u z y : ℝ}

def radius (n : ℕ) := (2:ℝ)^10 * eta n

/-- Assumptions on one cell in the transformed clock. The point solver
must enclose each signed rate, including a rate close to zero. -/
structure Cell (n : ℕ) (p : ℝ → ℝ × ℝ) (d g k : ℝ → ℝ) (a b m : ℝ) : Prop where
  bracket : Bracket d g k a b m
  length : b-a ≤ 1
  slope : 1/2^12 ≤ m
  query : Encloses p g a b (radius n)

/-- A time or distance observable, with the bound on its derivative in
the transformed clock and the error at a given probe. -/
structure Reading (n : ℕ) (f : ℝ → ℝ) (a b z y : ℝ) : Prop where
  smooth : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t
  speed : ∀ t ∈ Icc a b, |deriv f t| ≤ 16
  error : |f z-y| ≤ radius n

lemma displacement (hs : 1/2^12 ≤ m) (n : ℕ) : radius n / m ≤ tolerance n / 64 := by
  have ht := tolerance_pos n
  have hm : 0 < m := by linarith only [hs]
  rw [div_le_iff₀ hm,radius,scale]
  linarith only [mul_le_mul_of_nonneg_left hs ht.le,ht]

theorem Cell.refine (H : Cell n p d g k a b m)
    (hu : u ∈ Ioo a b) (h : IsLocalMin d u) :
    let w := narrow p (steps n) a b
    w.1 ∈ Icc a b ∧ w.2 ≤ bits n+7 ∧ |w.1-u| ≤ tolerance n/64 := by
  obtain ⟨hz,hc,he⟩ := narrow_bound H.bracket H.query hu ((H.bracket.minimum_iff hu).mp h)
    le_rfl le_rfl (Ioo_subset_Icc_self hu) (steps n)
  refine ⟨hz,hc,?_⟩
  rcases he with he | he
  · refine he.trans ?_
    rw [steps,pow_add,tolerance]
    have hh := div_le_div_of_nonneg_right H.length (show (0:ℝ) ≤ 2^bits n * 2^6 by positivity)
    convert! hh using 1
    ring
  exact (H.bracket.residual hu h hz he).trans (displacement H.slope n)

theorem Reading.accuracy (R : Reading n f a b z y)
    (hz : z ∈ Icc a b) (hu : u ∈ Icc a b) (hw : |z-u| ≤ tolerance n/64) :
    |f u-y| < tolerance n / 2 := by
  have hd := Convex.norm_image_sub_le_of_norm_deriv_le R.smooth
    (fun s hs => by rw [Real.norm_eq_abs]; exact R.speed s hs) (convex_Icc a b) hz hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm u z] at hd
  have he := R.error
  rw [radius,scale] at he
  linarith only [hd,hw,he,tolerance_pos n,abs_sub_le (f u) (f z) y]

/-- One run locates the same minimum for every requested reading.
The output interval centered at y has width at most 2^(-n). -/
theorem Cell.result (H : Cell n p d g k a b m) :
    let w := narrow p (steps n) a b
    w.2 ≤ bits n+7 ∧
      ∃! u, u ∈ Ioo a b ∧ IsLocalMin d u ∧
        ∀ f y, Reading n f a b w.1 y →
          f u ∈ Ioo (y-tolerance n/2) (y+tolerance n/2) ∧
            (y+tolerance n/2)-(y-tolerance n/2) ≤ 1/2^n := by
  obtain ⟨t,⟨ht,hd⟩,uniq⟩ := H.bracket.one_minimum
  obtain ⟨hz,hc,hw⟩ := H.refine ht hd
  refine ⟨hc,t,⟨ht,hd,?_⟩,fun s hs => uniq s ⟨hs.1,hs.2.1⟩⟩
  intro F Y R
  have h := abs_lt.mp (R.accuracy hz (Ioo_subset_Icc_self ht) hw)
  exact ⟨⟨by linarith only [h.1],by linarith only [h.2]⟩,by linarith only [requested n]⟩

/-- Endpoints are shared by adjacent cells. The seven search costs are
allowed to differ as their sign tests may terminate early. -/
theorem probe_count (n : ℕ) (counts : Fin 7 → ℕ)
    (h : ∀ i, counts i ≤ bits n + 7) :
    864 + 1 + ∑ i, counts i ≤ probes n := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simpa [probes] using Nat.add_le_add_left hs (864+1)

end Seven.Plan

end ThreeBody
