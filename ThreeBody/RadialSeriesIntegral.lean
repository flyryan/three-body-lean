module

public import ThreeBody.RadialSeriesComparison
public import ThreeBody.RadialSeriesTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The Kepler time integral and its strictly increasing inverse relation -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Sundman.RadialSeries

variable {e k r d t x y z a b f v u T s : ℝ} {n m : ℕ} {I R U B : ℝ → ℝ}

/-- Physical time per unit of mass-weighted radius. Extension below zero
makes the integrand continuous on the whole line. -/
def element (e k x : ℝ) := √x / √(2*(e*max x 0+k))

def flightTime (e k x : ℝ) := ∫ r in (0:ℝ)..x, element e k r

lemma element_cont (he : 0 ≤ e) (hk : 0 < k) : Continuous (element e k) := by
  unfold element
  refine continuous_id.sqrt.div ?_ ?_
  · fun_prop
  intro r
  have hv := le_max_right r (0:ℝ)
  positivity

theorem flight_rate (he : 0 ≤ e) (hk : 0 < k) (x : ℝ) :
    HasDerivAt (flightTime e k) (element e k x) x := by
  have h := element_cont he hk
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt

lemma element_at (hx : 0 ≤ x) (e k : ℝ) : element e k x = √x / √(2*(e*x+k)) := by
  rw [element,max_eq_left hx]

lemma element_pos (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) : 0 < element e k x := by
  rw [element_at hx.le]
  positivity

lemma flight_cont (he : 0 ≤ e) (hk : 0 < k) : Continuous (flightTime e k) :=
  continuous_iff_continuousAt.mpr fun x => (flight_rate he hk x).continuousAt

@[simp] lemma flight_zero (e k : ℝ) : flightTime e k 0 = 0 := by simp [flightTime]

theorem flight_strict (he : 0 ≤ e) (hk : 0 < k) :
    StrictMonoOn (flightTime e k) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (flight_cont he hk).continuousOn
  rw [interior_Ici]
  intro x hx
  rw [(flight_rate he hk x).deriv]
  exact element_pos he hk hx

theorem flight_pos (he : 0 ≤ e) (hk : 0 < k) (hx : 0 < x) : 0 < flightTime e k x := by
  simpa only [flight_zero] using flight_strict he hk (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

lemma compare_from_zero (hu : Continuous U) (hb : Continuous B) (h₀ : U 0 = B 0)
    (h : ∀ t, 0 < t → ∃ d ≥ 0, HasDerivAt (fun s => B s - U s) d t)
    (hx : 0 ≤ x) : U x ≤ B x := by
  have hm : MonotoneOn (fun s => B s - U s) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (hb.sub hu).continuousOn
    · rw [interior_Ici]
      intro t ht
      obtain ⟨_,_,hd⟩ := h t ht
      exact hd.differentiableAt.differentiableWithinAt
    rw [interior_Ici]
    intro t ht
    obtain ⟨_,hp,hd⟩ := h t ht
    exact hp.trans_eq hd.deriv.symm
  have hv := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  simpa only [h₀,sub_self,sub_nonneg] using hv

end ThreeBody.Sundman.RadialSeries
