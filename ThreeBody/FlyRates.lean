module

public import ThreeBody.FlyField

/-! # Derivatives of the regularized vectors throughout a flight -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

def Run (z : ℝ → Phase) (T : ℝ) := FlowPiece field (· ∈ domain) T z

lemma keep {f : ℝ → ℝ} (h : ∀ t ∈ Icc a b, HasDerivAt f 0 t)
    (ha : a ≤ b) : f b = f a := by
  rcases ha.eq_or_lt with he|he
  · rw [he]
  obtain ⟨t,_,hh⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) he
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  rwa [eq_div_iff (sub_pos.mpr he).ne',zero_mul,eq_comm,sub_eq_zero] at hh

lemma increasing {f g : ℝ → ℝ} (h : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hp : ∀ t ∈ Icc a b, 0 ≤ g t) (ha : a ≤ b) : f a ≤ f b := by
  rcases ha.eq_or_lt with he|he
  · rw [he]
  obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope f g he
    (fun t ht => (h t ht).continuousAt.continuousWithinAt)
    (fun t ht => h t (Ioo_subset_Icc_self ht))
  rw [eq_div_iff (sub_pos.mpr he).ne'] at hh
  exact sub_nonneg.mp (hh ▸ mul_nonneg (hp t (Ioo_subset_Icc_self ht)) (sub_nonneg.mpr ha))

variable {z : ℝ → Phase}
namespace Run
variable (H : Run z T)
include H

lemma shorter (ht : t ≤ T) : Run z t := FlowPiece.prefix H ht

lemma valid (ht : t ∈ Icc 0 T) : z t ∈ domain := (H t ht).1

lemma deriv (ht : t ∈ Icc 0 T) : HasDerivAt z (field (z t)) t := (H t ht).2

lemma cont : ContinuousOn z (Icc 0 T) :=
  fun _ ht => (H.deriv ht).continuousAt.continuousWithinAt

lemma du (ht : t ∈ Icc 0 T) : HasDerivAt (root ∘ z) (rate (z t)) t :=
  (H.deriv ht).fst

lemma dw (ht : t ∈ Icc 0 T) : HasDerivAt (rate ∘ z) (bend (z t)) t :=
  (H.deriv ht).snd.fst

lemma dy (ht : t ∈ Icc 0 T) :
    HasDerivAt (outer ∘ z) (length (z t) • speed (z t)) t := (H.deriv ht).snd.snd.fst

lemma dv (ht : t ∈ Icc 0 T) :
    HasDerivAt (speed ∘ z) (length (z t) • gravity (z t)) t := (H.deriv ht).snd.snd.snd.fst

lemma dh (ht : t ∈ Icc 0 T) : HasDerivAt (innerEnergy ∘ z) (change (z t)) t :=
  (H.deriv ht).snd.snd.snd.snd

lemma dl (ht : t ∈ Icc 0 T) :
    HasDerivAt (length ∘ z) (2 * ⟪root (z t),rate (z t)⟫) t := (H.du ht).norm_sq

lemma dx (ht : t ∈ Icc 0 T) : HasDerivAt (base ∘ z) ((2:ℝ) • flowBase (z t)) t := by
  convert! (H.du ht).pow 2 using 1
  simp [Complex.real_smul,flowBase,mul_assoc]

lemma dminus (ht : t ∈ Icc 0 T) :
    HasDerivAt (minus ∘ z) (length (z t) • speed (z t) - flowBase (z t)) t := by
  convert! (H.dy ht).sub ((H.dx ht).const_smul (1/2:ℝ)) using 1
  rw [smul_smul]; norm_num

lemma dplus (ht : t ∈ Icc 0 T) :
    HasDerivAt (plus ∘ z) (length (z t) • speed (z t) + flowBase (z t)) t := by
  convert! (H.dy ht).add ((H.dx ht).const_smul (1/2:ℝ)) using 1
  rw [smul_smul]; norm_num

end Run

end ThreeBody.Release.Escape.Lift
