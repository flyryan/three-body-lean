module

public import ThreeBody.ObliqueBand

/-! # Bounds for the shrinking angular window -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

namespace Band
variable (N : Band P s K Tmax)
include N

lemma Q_eq (ht : t ∈ Ioo 0 P.T) :
    Q P s t = (s + radial P s t + P.a t * drift P s t) / (2*s) := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  have hs := N.strength
  unfold Q radial drift
  field_simp
  ring

lemma along {n : ℕ} (B : Power.Kernel n) (ht : t ∈ Ioo 0 P.T) :
    HasDerivAt (fun z => B.clock s (P.u z)) (rate P s n t) t := by
  have ha := N.gap _ (Ioo_subset_Ico_self ht)
  have hs := N.strength
  have hd := (B.clock_deriv hs (P.u t)).comp t (N.du _ ht)
  convert! hd using 1
  unfold rate Q bending radial
  rw [mul_pow, pow_add (P.a t) n 2]
  field_simp


lemma H_scaled (ht : t ∈ Ico 0 P.T) :
    |P.H t / P.ε| ≤ P.ε^2 * K^3 * Tmax := by
  rw [abs_div,abs_of_pos N.small,div_le_iff₀ N.small]
  exact (N.H_small ht).trans_eq (by ring)

lemma X_scaled (ht : t ∈ Ico 0 P.T) :
    |X P s t / P.ε - s * (P.C 0 / P.ε)| ≤ P.ε^2 * margin s K Tmax * Tmax := by
  rw [← mul_div_assoc,← sub_div,abs_div,abs_of_pos N.small,div_le_iff₀ N.small]
  exact (N.X_small ht).trans_eq (by ring)

lemma a_end : 0 ≤ P.a P.T := by
  apply ge_of_tendsto (end_tendsto N.time N.ac)
  filter_upwards [Ioo_mem_nhdsLT N.time] with x hx
  exact (N.gap _ (Ioo_subset_Ico_self hx)).le

end Band

namespace Layer
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M v : ℝ}
variable (A : Layer L p s lam K Tmax M v)
include A

lemma restrict {l : Filter ι} (hl : l ≤ L) : Layer l p s lam K Tmax M v :=
  ⟨A.strength,A.grav,A.bound,A.tracks.filter_mono hl,A.thin.mono_left hl,
    A.slope.mono_left hl,fun δ hδ => (A.expansion δ hδ).filter_mono hl⟩

lemma band : ∀ᶠ i in L, Band (p i) s K Tmax :=
  A.tracks.mono fun _ h => ⟨h.1,h.2.1,A.strength,A.bound,h.2.2⟩

lemma thin_sq : Tendsto (fun i => (p i).ε^2) L (𝓝 0) := by
  simpa using A.thin.pow 2

lemma thin_cube : Tendsto (fun i => (p i).ε^3) L (𝓝 0) := by
  simpa using A.thin.pow 3

lemma cos_zero : Tendsto (fun i => (p i).C 0) L (𝓝 0) := by
  have hv := A.slope.mul A.thin
  rw [mul_zero] at hv
  apply hv.congr'
  filter_upwards [A.band] with i N
  exact div_mul_cancel₀ _ N.small.ne'

lemma sin_one : Tendsto (fun i => (p i).S 0) L (𝓝 1) := by
  have hu := ((A.cos_zero.pow 2).const_sub 1).sqrt
  norm_num at hu
  apply hu.congr'
  filter_upwards [A.band] with i N
  rw [show 1 - (p i).C 0^2 = (p i).S 0^2 by linarith only [N.circle _ N.start],
    Real.sqrt_sq (N.sine 0 N.start).le]

lemma H_scaled (hx : ∀ᶠ i in L, x i ∈ Ico 0 (p i).T) :
    Tendsto (fun i => (p i).H (x i) / (p i).ε) L (𝓝 0) := by
  have hh := (A.thin_sq.mul_const (K^3)).mul_const Tmax
  rw [zero_mul,zero_mul] at hh
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [A.band,hx] with i N ht
  exact N.H_scaled ht

lemma X_scaled (hx : ∀ᶠ i in L, x i ∈ Ico 0 (p i).T) :
    Tendsto (fun i => X (p i) s (x i) / (p i).ε) L (𝓝 (s*v)) := by
  have hv := (A.thin_sq.mul_const (margin s K Tmax)).mul_const Tmax
  rw [zero_mul,zero_mul] at hv
  have hh : Tendsto (fun i =>
      X (p i) s (x i) / (p i).ε - s * ((p i).C 0 / (p i).ε)) L (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_const_nhds.squeeze' hv (Eventually.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [A.band,hx] with i N ht
    exact N.X_scaled ht
  simpa only [sub_add_cancel,zero_add] using hh.add (A.slope.const_mul s)

lemma lenz_err : Tendsto (fun i => (p i).ε^3 * margin s K Tmax * Tmax) L (𝓝 0) := by
  simpa only [zero_mul] using (A.thin_cube.mul_const (margin s K Tmax)).mul_const Tmax

lemma X_zero (hx : ∀ᶠ i in L, x i ∈ Ico 0 (p i).T) :
    Tendsto (fun i => X (p i) s (x i)) L (𝓝 0) := by
  have hv := (A.X_scaled hx).mul A.thin
  rw [mul_zero] at hv
  apply hv.congr'
  filter_upwards [A.band] with i N
  exact div_mul_cancel₀ _ N.small.ne'

lemma Y_limit (hx : ∀ᶠ i in L, x i ∈ Ico 0 (p i).T) :
    Tendsto (fun i => Y (p i) s (x i)) L (𝓝 s) := by
  have hh : Tendsto (fun i => Y (p i) s (x i) - s * (p i).S 0) L (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (tendsto_const_nhds.squeeze' A.lenz_err (Eventually.of_forall fun _ => abs_nonneg _) ?_)
    filter_upwards [A.band,hx] with i N ht
    exact N.Y_small ht
  simpa only [sub_add_cancel,zero_add,mul_one] using hh.add (A.sin_one.const_mul s)

lemma drift_zero (hx : ∀ᶠ i in L, x i ∈ Ico 0 (p i).T) :
    Tendsto (fun i => drift (p i) s (x i)) L (𝓝 0) := by
  have hh := (A.thin_cube.mul_const (4*K^2)).mul_const Tmax
  rw [zero_mul,zero_mul] at hh
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [A.band,hx] with i N ht
  exact N.drift_small ht

end Layer

end ThreeBody.Release.Oblique
