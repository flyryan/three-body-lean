module

public import ThreeBody.ObliqueMatch

/-! # Control of the residual and the omitted clock tail -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def impulseError (P : Track) (s lam M t : ℝ) :=
  (reducedH P t / P.ε^3 -
    (quadRate P lam * Power.second.clock s (P.u t) +
     P.ε * octRate P lam M * Power.third.clock s (P.u t))) / P.ε

lemma Band.impulse_sample (N : Band P s K Tmax) (lam M : ℝ)
    (ht : t ∈ Ioo 0 P.T) :
    ∃ z ∈ Ioo 0 P.T, impulseError P s lam M t = torqueError P s lam M z * t := by
  have hz : impulseError P s lam M 0 = 0 := by
    simp [impulseError,reducedH,N.zero,N.rest,Power.Kernel.clock_zero]
  have hc : ContinuousOn (impulseError P s lam M) (Ico 0 P.T) :=
    (((N.Hc.div_const _).div_const _).sub
      ((continuousOn_const.mul ((Power.second.clock_cont N.strength).comp_continuousOn N.uc)).add
       (continuousOn_const.mul ((Power.third.clock_cont N.strength).comp_continuousOn N.uc)))).div_const _
  have hd (x : ℝ) (hx : x ∈ Ioo 0 P.T) :
      HasDerivAt (impulseError P s lam M) (torqueError P s lam M x) x := by
    have := N.small
    have := N.sine _ N.start
    convert! ((((N.dH x hx).div_const (P.S 0)).div_const (P.ε^3)).sub
      (((N.along Power.second hx).const_mul (quadRate P lam)).add
        ((N.along Power.third hx).const_mul (P.ε * octRate P lam M)))).div_const P.ε using 1
    unfold torqueError sineRatio
    field_simp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope
    (impulseError P s lam M) (torqueError P s lam M) ht.1
    (hc.mono (fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩))
    (fun _ h => hd _ (Ioo_subset_Ioo_right ht.2.le h))
  rw [hz,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at he
  exact ⟨x,Ioo_subset_Ioo_right ht.2.le hx,he.symm⟩

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A

variable {x : ι → ℝ}

lemma impulse_error (hx : ∀ᶠ i in L, Probe (p i) (x i)) :
    Tendsto (fun i => impulseError (p i) s lam M (x i)) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, impulseError (p i) s lam M (x i) =
      torqueError (p i) s lam M t * x i := by
    filter_upwards [A.band,hx] with i N ht
    exact N.impulse_sample _ _ ht.inside
  obtain ⟨w,hw,he⟩ := select_points hh
  have hu := (A.torque_match hw).zero_mul_isBoundedUnder_le (g := x) (by
    refine ⟨Tmax,?_⟩
    change ∀ᶠ i in L, ‖x i‖ ≤ Tmax
    filter_upwards [A.band,hx] with i N ht
    rw [Real.norm_eq_abs,abs_of_pos ht.inside.1]
    exact ht.inside.2.le.trans N.cap)
  exact hu.congr' (he.mono fun _ h => h.symm)

lemma tail_zero {n : ℕ} (B : Power.Kernel n) (hx : ∀ᶠ i in L, Probe (p i) (x i)) :
    Tendsto (fun i => (B.value s - B.clock s ((p i).u (x i))) / (p i).ε^3)
      L (𝓝 0) := by
  have hs := A.strength
  have hz := A.thin_cube.mul_const (4*s/3)
  rw [zero_mul] at hz
  refine tendsto_const_nhds.squeeze' hz ?_ ?_
  · filter_upwards [A.thin_pos] with i he
    exact div_nonneg (sub_nonneg.mpr (B.clock_le hs _)) (pow_nonneg he.le _)
  filter_upwards [A.thin_pos,A.fast hx] with i he h
  have hp := (by positivity : 0 < 1 / (p i).ε^2)
  have hu := hp.trans h
  apply (div_le_div_of_nonneg_right (B.tail_bound hs hu) (pow_nonneg he.le 3)).trans
  calc
    _ ≤ 4*s / (3 * (1 / (p i).ε^2)^3) / (p i).ε^3 := by gcongr
    _ = (p i).ε^3 * (4*s/3) := by field_simp

lemma first_tail {n : ℕ} (B : Power.Kernel n) (hx : ∀ᶠ i in L, Probe (p i) (x i)) :
    Tendsto (fun i => (B.value s - B.clock s ((p i).u (x i))) / (p i).ε)
      L (𝓝 0) := by
  have hh := (A.tail_zero B hx).mul (A.thin.pow 2)
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [A.thin_pos] with i h
  field_simp

end Window

end ThreeBody.Release.Oblique
