module

public import ThreeBody.Peak

/-! # A moving maximum, with no differentiability assumption on its location

The data are the inequalities on the closed rectangle in draft CF.
The derivative in the first coordinate holds time fixed. The second
coordinate is elapsed time at fixed scaled energy. The bounds below
already imply a unique transition, without differentiating a maximizer.
-/
@[expose] public section
noncomputable section
open Set
open scoped Classical
namespace ThreeBody.Lobe

def left : ℝ := 55/100
def right : ℝ := 70/100
def cap : ℝ := 1/20
def window := Icc left right
def band := Icc (0 : ℝ) cap
theorem ordered : left < right := by norm_num [left,right]
theorem positive : 0 < cap := by norm_num [cap]
theorem base_mem : 0 ∈ band := left_mem_Icc.mpr positive.le
theorem cap_mem : cap ∈ band := right_mem_Icc.mpr positive.le

/-- Pointwise bounds, including the unscaled vertical curvature. -/
structure Bounds (S : ℝ → ℝ → ℝ) (floor : ℝ) : Prop where
  low : ∀ k ∈ band, S k left < floor ∧ S k right < floor
  time : ∀ k ∈ band, ∀ t ∈ window, DifferentiableAt ℝ (S k) t
  bend : ∀ k ∈ band, ∀ t ∈ window, DifferentiableAt ℝ (deriv (S k)) t
  slopes : ∀ k ∈ band, 4/100 < deriv (S k) left ∧ deriv (S k) right < -4/100
  curvature : ∀ k ∈ band, ∀ t ∈ Ioo left right,
    -3/4 < deriv (deriv (S k)) t ∧ deriv (deriv (S k)) t < -58/100
  energy : ∀ t ∈ window, ∀ k ∈ band, DifferentiableAt ℝ (fun z => S z t) k
  rate : ∀ t ∈ window, ∀ k ∈ Ioo 0 cap,
    -5/1000 < deriv (fun z => S z t) k ∧ deriv (fun z => S z t) k < -36/10000

namespace Bounds
variable {S : ℝ → ℝ → ℝ} {floor k u v t y : ℝ} (H : Bounds S floor)
include H

theorem turn_exists (hk : k ∈ band) :
    ∃ p, Peak (S k) left p right ∧ deriv (S k) p = 0 := by
  apply of_curvature ordered
  · exact continuousOn_of_forall_continuousAt fun x hx => (H.time k hk x hx).continuousAt
  · exact continuousOn_of_forall_continuousAt fun x hx => (H.bend k hk x hx).continuousAt
  · exact fun x hx => (H.time k hk x (Ioo_subset_Icc_self hx)).hasDerivAt
  · intro x hx
    linarith only [(H.curvature k hk x hx).2]
  · linarith only [(H.slopes k hk).1]
  linarith only [(H.slopes k hk).2]

def turn (k : ℝ) : ℝ :=
  if h : k ∈ band then (H.turn_exists h).choose else 0

def top (k : ℝ) : ℝ := S k (H.turn k)

theorem peak (hk : k ∈ band) : Peak (S k) left (H.turn k) right := by
  unfold turn
  rw [dite_eq_left hk]
  exact (H.turn_exists hk).choose_spec.1

theorem stationary (hk : k ∈ band) : deriv (S k) (H.turn k) = 0 := by
  unfold turn
  rw [dite_eq_left hk]
  exact (H.turn_exists hk).choose_spec.2

theorem mem (hk : k ∈ band) : H.turn k ∈ window :=
  Ioo_subset_Icc_self (H.peak hk).inside

theorem drop_at (ht : t ∈ window) (hu : u ∈ band) (hv : v ∈ band) (hle : u ≤ v) :
    36/10000 * (v-u) ≤ S u t - S v t ∧ S u t - S v t ≤ 5/1000 * (v-u) := by
  have hc : ContinuousOn (fun z => S z t) band :=
    continuousOn_of_forall_continuousAt fun k hk => (H.energy t ht k hk).continuousAt
  have hd : DifferentiableOn ℝ (fun z => S z t) (interior band) :=
    fun k hk => (H.energy t ht k (interior_subset hk)).differentiableWithinAt
  have hb : interior band = Ioo 0 cap := interior_Icc
  have hi := (convex_Icc (0 : ℝ) cap).image_sub_le_mul_sub_of_deriv_le hc hd
    (fun k hk => (H.rate t ht k (hb ▸ hk)).2.le) u hu v hv hle
  have lo := (convex_Icc (0 : ℝ) cap).mul_sub_le_image_sub_of_le_deriv hc hd
    (fun k hk => (H.rate t ht k (hb ▸ hk)).1.le) u hu v hv hle
  constructor <;> linarith only [hi,lo]

/-- Compare the two profiles first at the old maximum and then at the new
one. Both bounds on the rate survive taking the maximum. -/
theorem drop (hu : u ∈ band) (hv : v ∈ band) (hle : u ≤ v) :
    36/10000 * (v-u) ≤ H.top u - H.top v ∧ H.top u - H.top v ≤ 5/1000 * (v-u) := by
  constructor
  · exact (H.drop_at (H.mem hv) hu hv hle).1.trans
      (sub_le_sub ((H.peak hu).maximum (H.mem hv)) le_rfl)
  exact (sub_le_sub le_rfl ((H.peak hv).maximum (H.mem hu))).trans
    (H.drop_at (H.mem hu) hu hv hle).2

theorem decreases : StrictAntiOn H.top band := by
  intro a ha b hb hab
  linarith only [(H.drop ha hb hab.le).1,hab]

theorem cont : ContinuousOn H.top band := by
  have h : LipschitzOnWith 1 H.top band := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    rw [abs_le]
    rcases le_total a b with hab|hab
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      obtain ⟨p,q⟩ := H.drop ha hb hab
      constructor <;> linarith only [p,q,hab]
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    obtain ⟨p,q⟩ := H.drop hb ha hab
    constructor <;> linarith only [p,q,hab]
  exact h.continuousOn

/-- The upper-height tolerance in CF equals the minimum total drop
of the maximum across the energy band. -/
theorem crossing (small : H.top 0 - floor < 18/100000)
    (hf : floor ≤ y) (hy : y < H.top 0) :
    ∃! k, k ∈ Ioo 0 cap ∧ H.top k = y := by
  have h := (H.drop base_mem cap_mem positive.le).1
  have h' : H.top cap < y := by
    unfold cap at *
    linarith only [h,small,hf]
  obtain ⟨k,hk,he⟩ := intermediate_value_Ioo' positive.le H.cont
    (show y ∈ Ioo _ _ from ⟨h',hy⟩)
  refine ⟨k,⟨hk,he⟩,?_⟩
  rintro m ⟨hm,hm'⟩
  exact H.decreases.injOn (Ioo_subset_Icc_self hm) (Ioo_subset_Icc_self hk) (hm'.trans he.symm)

end Bounds
end ThreeBody.Lobe
