module

public import ThreeBody.PowerTail
public import ThreeBody.PowerTidalRate

/-! # The sharp cubic correction to the isolated fall time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Power

/-- A single comparison of clocks, avoiding interchange of limits and
integration at a moving endpoint. -/
def residual (P : Track) (s lam t : ℝ) :=
  (elapsed.clock s (P.u t) - t) / P.ε^3 -
    2*lam/s * (first.clock s (P.u t) - 2 * third.clock s (P.u t))

def residualRate (P : Track) (s lam t : ℝ) :=
  (rate P s 0 t - 1) / P.ε^3 - 2*lam/s * (rate P s 1 t - 2 * rate P s 3 t)

lemma Law.residual_sample {P : Track} {s : ℝ} (H : Law P) (hs : 0 < s) (lam : ℝ) :
    ∃ t ∈ Ioo 0 P.T, residual P s lam P.T = residualRate P s lam t * P.T := by
  have hc (n : ℕ) (K : Kernel n) : ContinuousOn (fun z => K.clock s (P.u z)) (Icc 0 P.T) :=
    (K.clock_cont hs).comp_continuousOn H.uc
  have hy : ContinuousOn (residual P s lam) (Icc 0 P.T) :=
    (((hc _ elapsed).sub (continuousOn_id' _)).div_const _).sub
      (continuousOn_const.mul ((hc _ first).sub (continuousOn_const.mul (hc _ third))))
  have hd (t : ℝ) (ht : t ∈ Ioo 0 P.T) :
      HasDerivAt (residual P s lam) (residualRate P s lam t) t :=
    (((elapsed.along hs H ht).sub (hasDerivAt_id' t)).div_const (P.ε^3)).sub
      (((first.along hs H ht).sub ((third.along hs H ht).const_mul 2)).const_mul (2*lam/s))
  obtain ⟨t,ht,he⟩ := H.sample H.finish hy (fun z hz => (hd z hz).differentiableAt)
  have h₀ : residual P s lam 0 = 0 := by simp [residual,H.rest,Kernel.clock_zero]
  rw [(hd _ ht).deriv,h₀,sub_zero] at he
  exact ⟨t,ht,he⟩

lemma correction_value {s : ℝ} (hs : 0 < s) (lam : ℝ) :
    -(2*lam/s * (first.value s - 2 * third.value s)) =
      11 * π * lam / (32 * s * √(2*s)) := by
  have hp : 0 < √(2*s) := by positivity
  unfold Kernel.value
  rw [first_mass,third_mass]
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2*s)]
  ring

namespace Family
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {d : ι → ℝ}
variable {s lam Tmax : ℝ} (A : Family L p s lam Tmax d)
include A

lemma residual_zero (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) s lam δ) :
    Tendsto (fun i => residual (p i) s lam (p i).T) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T,
      residual (p i) s lam (p i).T = residualRate (p i) s lam t * (p i).T :=
    A.bounds.mono fun _ B => B.residual_sample A.strength lam
  obtain ⟨x,hx,he⟩ := select_points hh
  have hd : Tendsto (fun i => residualRate (p i) s lam (x i)) L (𝓝 0) := by
    apply A.by_gap hx
    intro l hl c _ ha
    have B := A.restrict hl
    have ht := hx.filter_mono hl
    have h₁ := B.rate_change_limit (fun δ hδ => (hc δ hδ).filter_mono hl) ht ha
    have h₂ := ((B.rate_limit 1 ht ha).sub
      ((B.rate_limit 3 ht ha).const_mul 2)).const_mul (2*lam/s)
    have hz := h₁.sub h₂
    rw [pow_one,sub_self] at hz
    exact hz
  have ht := hd.mul A.time_limit
  rw [zero_mul] at ht
  exact ht.congr' (he.mono fun _ h => h.symm)

/-- The coefficient is positive for positive masses. This compares against
the fall time to collision of the isolated close pair, in the same units. -/
theorem time_correction
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in L, Tidal (p i) s lam δ) :
    Tendsto (fun i => ((p i).T - π / (2 * √(2*s))) / (p i).ε^3) L
      (𝓝 (11 * π * lam / (32 * s * √(2*s)))) := by
  have ht := ((A.at_end first).sub ((A.at_end third).const_mul 2)).const_mul (2*lam/s)
  have h := (ht.neg.sub (A.residual_zero hc)).sub (A.tail_zero elapsed)
  rw [sub_zero,sub_zero,correction_value A.strength] at h
  apply h.congr'
  filter_upwards with i
  rw [time_value A.strength]
  unfold residual
  ring

end Family
end ThreeBody.Release.Power
