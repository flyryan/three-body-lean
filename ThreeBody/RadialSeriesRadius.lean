module

public import ThreeBody.RadialSeriesPrimitive

/-! # Inverting the radial time integral on the entire half-line -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

lemma element_mono (he : 0 ≤ e) (hk : 0 < k) :
    MonotoneOn (element e k) (Ici 0) := by
  intro x hx y hy hxy
  have h₁ := sum_pos he hk hx
  have h₂ := sum_pos he hk hy
  have ha : 0 ≤ x := hx
  have hb : 0 ≤ y := hy
  rw [element_at ha,element_at hb,← sq_le_sq₀ (by positivity) (by positivity),
    div_pow,div_pow,sq_sqrt ha,sq_sqrt hb,
    sq_sqrt (by positivity),sq_sqrt (by positivity),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hxy hk.le]

lemma time_lower (he : 0 ≤ e) (hk : 0 < k) (hx : 0 ≤ x) :
    2*(x*element e k x)/3 ≤ flightTime e k x := by
  have h := lower_flight he hk hx 1
  rw [lower,base,scale,sqrt_sq hx] at h
  rw [element_at hx,← mul_div_assoc]
  exact h

theorem time_onto (he : 0 ≤ e) (hk : 0 < k) (ht : 0 ≤ t) :
    ∃ x ≥ 0, flightTime e k x = t := by
  have hp := element_pos he hk (show (0:ℝ)<1 by norm_num)
  let b := max 1 (3*t / (2*element e k 1))
  have hb : 1 ≤ b := le_max_left _ _
  have hn := zero_le_one.trans hb
  have hh : 3*t ≤ b * (2*element e k 1) :=
    (div_le_iff₀ (by positivity : 0 < 2*element e k 1)).mp (le_max_right _ _)
  have hu : t ≤ flightTime e k b := by
    apply le_trans _ (time_lower he hk hn)
    linarith only [hh,mul_le_mul_of_nonneg_left
      (element_mono he hk (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hn) hb) hn]
  obtain ⟨x,hx,h⟩ := intermediate_value_Icc hn (flight_cont he hk).continuousOn
    (show t ∈ Icc (flightTime e k 0) (flightTime e k b) from ⟨by simpa using ht,hu⟩)
  exact ⟨x,hx.1,h⟩

/-- Radius, determined by time remaining until impact. -/
def distanceAt (e k : ℝ) := Function.invFunOn (flightTime e k) (Ici 0)

lemma distance_eq (he : 0 ≤ e) (hk : 0 < k) (hx : 0 ≤ x) :
    distanceAt e k (flightTime e k x) = x :=
  (flight_strict he hk).injOn.leftInvOn_invFunOn hx

theorem distance_spec (he : 0 ≤ e) (hk : 0 < k) (ht : 0 < t) :
    0 < distanceAt e k t ∧ flightTime e k (distanceAt e k t) = t := by
  obtain ⟨x,hx,rfl⟩ := time_onto he hk ht.le
  rw [distance_eq he hk hx]
  exact ⟨hx.lt_of_ne fun h => by rw [← h,flight_zero] at ht; exact lt_irrefl _ ht,rfl⟩

end ThreeBody.Sundman.RadialSeries
