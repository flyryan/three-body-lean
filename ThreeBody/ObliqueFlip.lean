module

public import ThreeBody.ObliqueCritical

/-! # A finite angular exclusion test on either side of a possible binary -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

/-- Reverse the ordered inner pair and choose the positive orientation again. -/
def flip (P : Track) : Track :=
  { P with C := -P.C, H := -P.H, g := -P.g }

lemma Law.flip_law (N : Law P s) : Law (flip P) s where
  small := N.small
  time := N.time
  ac := N.ac
  uc := N.uc
  Hc := N.Hc.neg
  Cc := N.Cc.neg
  Sc := N.Sc
  gap := N.gap
  circle := by
    intro t ht
    simp only [flip,Pi.neg_apply,neg_sq]
    exact N.circle _ ht
  sine := N.sine
  unit := N.unit
  rest := N.rest
  zero := by simp [flip,N.zero]
  finish := by
    intro h
    obtain ⟨hu,hh,hc,hs,hz⟩ := N.finish h
    exact ⟨hu,hh.neg,hc.neg,hs,hz⟩
  da := N.da
  du := by
    intro t ht
    simp only [flip,Pi.neg_apply,neg_sq]
    exact N.du _ ht
  dH := by
    intro t ht
    simpa only [flip,Pi.neg_apply,mul_neg,neg_mul] using (N.dH _ ht).neg
  dC := by
    intro t ht
    simpa only [flip,Pi.neg_apply,neg_mul] using (N.dC _ ht).neg
  dS := by
    intro t ht
    simpa only [flip,Pi.neg_apply,neg_neg,mul_neg,neg_mul] using N.dS _ ht

lemma Control.flip_control (N : Control P K) : Control (flip P) K where
  radius := N.radius
  speed := N.speed
  spin := by
    intro t ht
    simp only [flip,Pi.neg_apply,neg_sq]
    exact N.spin _ ht
  force := N.force
  torque := by
    intro t ht
    simp only [flip,Pi.neg_apply,abs_neg]
    exact N.torque _ ht
  recoil := N.recoil

lemma Close.flip_close {δ : ℝ} (N : Close P lam δ) : Close (flip P) lam δ := by
  intro t ht
  simp only [flip,Pi.neg_apply,mul_neg,neg_sub_neg,abs_sub_comm (3*lam*P.C t)]
  exact N _ ht

/-- A pointwise test independent of any limiting argument. -/
theorem Band.exterior_positive (N : Band P s K Tmax)
    (hl : 0 < lam) {δ : ℝ} (hd : 0 < δ) (hg : Close P lam δ)
    (h : δ ≤ lam * P.C 0) : 0 < P.a P.T ∧ P.C P.T = 1 := by
  have hp := pos_of_mul_pos_right (hd.trans_le h) hl.le
  have hh : Near P s lam K Tmax (P.C 0) :=
    ⟨N.toLaw,N.toControl,N.strength,hl,N.bound,N.cap,hp,
      half_lt_self hp,fun _ ht => (hg _ ht).trans h⟩
  exact ⟨hh.positive,hh.cosine⟩

theorem Band.exterior_negative (N : Band P s K Tmax)
    (hl : 0 < lam) {δ : ℝ} (hd : 0 < δ) (hg : Close P lam δ)
    (h : δ ≤ lam * -P.C 0) : 0 < P.a P.T ∧ P.C P.T = -1 := by
  have hh : Band (flip P) s K Tmax :=
    ⟨N.flip_law,N.flip_control,N.strength,N.bound,N.cap⟩
  obtain ⟨hp,hc⟩ := hh.exterior_positive hl hd hg.flip_close h
  change -P.C P.T = 1 at hc
  exact ⟨hp,by linarith only [hc]⟩

end ThreeBody.Release.Oblique
