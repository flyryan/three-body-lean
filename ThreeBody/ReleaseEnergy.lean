module

public import ThreeBody.NoReturn
public import ThreeBody.MovingCenter

/-! # Energy and a speed bound for a release from rest -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {T t : ℝ} {q v : ℝ → Bodies E} {Q V : Bodies E}

theorem Drop.energy (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    M.energyOf (q t) (v t) = -M.binding (q 0) := by
  obtain ⟨F,h⟩ := M.exists_euler
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (fun u => M.energyOf (q u) (v u)) 0 s := by
    have hv := ((H.columns h hs).energy).div_const 2
    simp only [one_mul,Euler.soft_zero,zero_div] at hv
    apply hv.congr_of_eventuallyEq
    filter_upwards with u
    rw [M.energy_eq h,launchEnergy]
    simp only [Euler.Path.energy2,massColumns]
    ring
  have he := constant_of_has_deriv_right_zero (f := fun u => M.energyOf (q u) (v u))
    (a := 0) (b := T) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  rw [he,H.rest]
  simp [Masses.energyOf,Masses.spread,Masses.relative]

theorem Drop.stationary (H : Drop M T q v) (ht : t ∈ Icc 0 T) : M.center (v t) = 0 := by
  have hd (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt (fun u => M.center (v u)) 0 s := by
    have hh := M.center_deriv (H.newton s hs)
    rwa [M.center_accel] at hh
  have he := constant_of_has_deriv_right_zero (f := fun u => M.center (v u))
    (a := 0) (b := T) (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ht
  rw [he,H.rest]
  simp [Masses.center]

def allForces (M : Masses) := M.G*M.m₁*M.m₂+M.G*M.m₂*M.m₃+M.G*M.m₁*M.m₃
def leastMass (M : Masses) := min M.m₁ (min M.m₂ M.m₃)

lemma all_pos (M : Masses) : 0 < allForces M := by
  have := M.grav
  have := M.h₁
  have := M.h₂
  have := M.h₃
  unfold allForces
  positivity

lemma least_pos (M : Masses) : 0 < leastMass M :=
  lt_min M.h₁ (lt_min M.h₂ M.h₃)

lemma binding_upper (M : Masses) (hq : triangle Q) (ha : d23 Q ≤ d12 Q)
    (hb : d23 Q ≤ d13 Q) : M.binding Q ≤ allForces M / ‖x Q‖ := by
  obtain ⟨_,hp,_⟩ := Sundman.lengths (Sundman.ordinary_triangle M hq)
  have h₁ := M.h₁
  have h₂ := M.h₂
  have h₃ := M.h₃
  have hg := M.grav
  have hx : ‖x Q‖ ≤ ‖Q.2.1-Q.1‖ := le_of_sq_le_sq ha (norm_nonneg _)
  have hy : ‖x Q‖ ≤ ‖Q.2.2-Q.1‖ := le_of_sq_le_sq hb (norm_nonneg _)
  rw [Masses.binding,allForces,add_div,add_div]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_left (by positivity) hp hx) le_rfl)
    (div_le_div_of_nonneg_left (by positivity) hp hy)

theorem Drop.speed_limit (H : Drop M T q v) (ht : t ∈ Icc 0 T)
    (ha : d23 (q t) ≤ d12 (q t)) (hb : d23 (q t) ≤ d13 (q t)) :
    M.spread (v t) * ‖x (q t)‖ ≤ 2 * allForces M := by
  have h := H.energy ht
  have hp := Sundman.binding_pos M (Sundman.ordinary_triangle M (H.rank 0 (left_mem_Icc.mpr H.time.le)))
  have hx : 0 < ‖x (q t)‖ := (Sundman.ordinary_triangle M (H.rank t ht)).2.1
  have hb' := binding_upper M (H.rank t ht) ha hb
  rw [Masses.energyOf] at h
  rw [← le_div_iff₀ hx,mul_div_assoc]
  linarith only [h,hp,hb']

end ThreeBody.Release
