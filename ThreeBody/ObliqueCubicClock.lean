module

public import ThreeBody.ObliqueCubicRate

/-! # Integrating the cubic rate on a variable interval before contact -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def fifth : Power.Kernel 5 := Power.fourth.step

lemma fifth_mass : fifth.mass = 231*π/2048 := by
  unfold fifth
  simp only [Power.Kernel.step,Power.fourth_mass]
  norm_num
  ring

def cubicError (P : Track) (s lam M v t : ℝ) :=
  (reducedH P t / P.ε^3 -
    firstDrive P lam M (Power.second.clock s (P.u t)) (Power.third.clock s (P.u t))) /
    P.ε^3 - highDrive lam M v (Power.third.clock s (P.u t)) (Power.fourth.clock s (P.u t))
      (fifth.clock s (P.u t))

lemma Band.cubic_sample (N : Band P s K Tmax) (lam M v : ℝ) (ht : t ∈ Ioo 0 P.T) :
    ∃ z ∈ Ioo 0 P.T, cubicError P s lam M v t = cubicRate P s lam M v z * t := by
  have hz : cubicError P s lam M v 0 = 0 := by
    simp [cubicError,reducedH,N.zero,N.rest,Power.Kernel.clock_zero,firstDrive,highDrive]
  have h₂ := (Power.second.clock_cont N.strength).comp_continuousOn N.uc
  have h₃ := (Power.third.clock_cont N.strength).comp_continuousOn N.uc
  have h₄ := (Power.fourth.clock_cont N.strength).comp_continuousOn N.uc
  have h₅ := (fifth.clock_cont N.strength).comp_continuousOn N.uc
  have hc : ContinuousOn (cubicError P s lam M v) (Ico 0 P.T) :=
    ((((N.Hc.div_const _).div_const _).sub
      ((continuousOn_const.mul h₂).add (continuousOn_const.mul h₃))).div_const _).sub
        (((continuousOn_const.mul h₃).add (continuousOn_const.mul h₄)).add
          (continuousOn_const.mul h₅))
  have hd (x : ℝ) (hx : x ∈ Ioo 0 P.T) :
      HasDerivAt (cubicError P s lam M v) (cubicRate P s lam M v x) x := by
    have := N.small
    have := N.sine _ N.start
    have hlow := ((N.along Power.second hx).const_mul (3*lam*P.C 0)).add
      ((N.along Power.third hx).const_mul (P.ε*(3*lam*M/2)))
    have hhigh := (((N.along Power.third hx).const_mul (-(15/2)*lam*M*v^2)).add
      ((N.along Power.fourth hx).const_mul (-(15/8)*lam*(1+3*M^2)*v))).add
        ((N.along fifth hx).const_mul (-(15/16)*lam*M*(1+M^2)))
    convert! (((((N.dH x hx).div_const (P.S 0)).div_const (P.ε^3)).sub hlow).div_const
      (P.ε^3)).sub hhigh using 1
    unfold cubicRate sineRatio firstDrive highDrive
    field_simp
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope
    (cubicError P s lam M v) (cubicRate P s lam M v) ht.1
    (hc.mono (fun _ h => ⟨h.1,h.2.trans_lt ht.2⟩))
    (fun _ h => hd _ (Ioo_subset_Ioo_right ht.2.le h))
  rw [hz,sub_zero,sub_zero,eq_div_iff ht.1.ne'] at he
  exact ⟨x,Ioo_subset_Ioo_right ht.2.le hx,he.symm⟩

namespace Window
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {M δ v : ℝ}
variable (A : Window L p s lam K Tmax M)
include A


variable {x : ι → ℝ}

lemma cubic_error (G : Profiles L p lam M)
    (hv : Tendsto (fun i => (p i).C 0/(p i).ε) L (𝓝 v))
    (hx : ∀ᶠ i in L, Probe (p i) (x i)) :
    Tendsto (fun i => cubicError (p i) s lam M v (x i)) L (𝓝 0) := by
  have hh : ∀ᶠ i in L, ∃ t ∈ Ioo 0 (p i).T, cubicError (p i) s lam M v (x i) =
      cubicRate (p i) s lam M v t * x i := by
    filter_upwards [A.band,hx] with i N ht
    exact N.cubic_sample _ _ _ ht.inside
  obtain ⟨w,hw,he⟩ := select_points hh
  have hu := (A.cubic_match G hv hw).zero_mul_isBoundedUnder_le (g := x) (by
    refine ⟨Tmax,?_⟩
    change ∀ᶠ i in L, ‖x i‖ ≤ Tmax
    filter_upwards [A.band,hx] with i N ht
    rw [Real.norm_eq_abs,abs_of_pos ht.inside.1]
    exact ht.inside.2.le.trans N.cap)
  exact hu.congr' (he.mono fun _ h => h.symm)

lemma cubic_spin_error (hx : ∀ᶠ i in L, Probe (p i) (x i)) :
    Tendsto (fun i => (lastH (p i) / (p i).ε^3 -
      reducedH (p i) (x i) / (p i).ε^3) / (p i).ε^3) L (𝓝 0) := by
  have hz : Tendsto (fun i => (p i).ε^6) L (𝓝 0) := by simpa using A.thin.pow 6
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hz (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [A.band,hx] with i N ht
  rw [Function.comp_apply,← sub_div,div_div,← pow_add,abs_div,
    abs_of_pos (pow_pos N.small (3+3)),div_le_iff₀ (pow_pos N.small (3+3))]
  exact ht.spin.trans_eq (by ring)

end Window

end ThreeBody.Release.Oblique
