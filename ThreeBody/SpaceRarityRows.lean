module

public import ThreeBody.SpaceRarityScale

/-! # The homogeneous forms agree with the original sign data -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

variable {S K : Type} [CommRing S] [CommRing K]

lemma map_moving (φ : S →+* K) (k x t y z : S) :
    φ (moving k x t y z) = moving (φ k) (φ x) (φ t) (φ y) (φ z) := by
  simp only [moving,row4,row5,row6,row7,map_det,map_wide,map_thin,map_add,
    map_sub,map_mul,map_pow,map_neg,map_ofNat]

lemma map_quiet (φ : S →+* K) (k x t y z : S) :
    φ (quiet k x t y z) = quiet (φ k) (φ x) (φ t) (φ y) (φ z) := by
  simp only [quiet,row8,map_det,map_wide,map_thin,map_add,map_sub,map_mul,map_pow,
    map_neg,map_ofNat]

variable {k x t r y z d : ℝ}

lemma det_eq (k x t : ℝ) :
    det k x (x*t)=x^3*Locator.det k t := by
  unfold det Locator.det
  ring

lemma wide_eq (k x t r z : ℝ) :
    wide k x (x*t) (x*z*r) z=x^3*z*Locator.large k r t := by
  unfold wide Locator.large
  ring

lemma thin_eq (k x t r z : ℝ) :
    thin k x (x*t) (x*z*r) z=x^2*z*Locator.small k r t := by
  unfold thin Locator.small
  ring

lemma norm_eq (k x t r z : ℝ) :
    norm k x (x*t) (x*z*r) z=x^10*z^4*Locator.test k r t := by
  rw [norm,det_eq,wide_eq,thin_eq,Locator.test]
  ring

lemma row_moving (a n d k x t z : ℝ) :
    let A := x^3*z*(a*d)
    let B := x^2*z*(n*d)
    let D := z*(x^3*d)
    row4 x (x*t) A B D*row7 k x (x*t) A B D -
      row5 x (x*t) A B D*row6 k x (x*t) A B D =
      x^8*z^2*d^2*(Narrow.P4 a n t*Narrow.P7 a n t (k*t) -
        Narrow.P5 a n t*Narrow.P6 a n t (k*t)) := by
  dsimp only [row4,row5,row6,row7,Narrow.P4,Narrow.P5,Narrow.P6,Narrow.P7]
  ring

set_option maxHeartbeats 2400000 in
lemma row_quiet (a n d k x t z : ℝ) :
    row8 k x (x*t) (x^3*z*(a*d)) (x^2*z*(n*d)) (z*(x^3*d)) =
      x^12*z^3*d^3*Narrow.P8 a n t (k*t) := by
  unfold row8 Narrow.P8
  ring

lemma parts (r : ℝ) (hd : Locator.det k t ≠ 0) :
    Locator.large k r t=Locator.meanSq k r t*Locator.det k t ∧
    Locator.small k r t=Locator.quotient k r t*Locator.det k t :=
  ⟨(div_mul_cancel₀ _ hd).symm,(div_mul_cancel₀ _ hd).symm⟩

lemma moving_eq (x r z : ℝ) (hd : Locator.det k t ≠ 0) :
    moving k x (x*t) (x*z*r) z = x^8*z^2*Locator.det k t^2*Locator.minor k r t := by
  unfold moving
  rw [wide_eq,thin_eq,det_eq,(parts r hd).1,(parts r hd).2]
  exact row_moving ..

lemma quiet_eq (x r z : ℝ) (hd : Locator.det k t ≠ 0) :
    quiet k x (x*t) (x*z*r) z = x^12*z^3*Locator.det k t^3*Locator.residual k r t := by
  rw [quiet,wide_eq,thin_eq,det_eq,(parts r hd).1,(parts r hd).2]
  exact row_quiet ..

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
