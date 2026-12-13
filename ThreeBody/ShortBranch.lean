module

public import ThreeBody.DirectRange

/-! # An energy ordering on the early part of the direct branch

Comparing two different durations directly avoids any assumption about
second derivatives of the minimum action at a singular endpoint.
-/
@[expose] public section
noncomputable section
open Set
namespace ThreeBody
open Euler (Path)

lemma scale_sign {u d f a : ℝ} (hu : 1 < u) (ha : 0 ≤ a)
    (hd : a ≤ d) (hf : u^4*d < u*f) :
    4*d + 6*a*(1-1/u^2) < (3+(u^2)⁻¹^2)*(u*f) := by
  have hp := one_pos.trans hu
  have hy : 1 < u^4 := one_lt_pow₀ hu (by decide)
  have h1 : 2*(1-1/u^2) ≤ u^4-1 := by
    field_simp
    linarith only [mul_nonneg (sq_nonneg (u^2-1)) (show 0 ≤ u^2+2 by positivity)]
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  have h3 := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hy.le)
  have h4 : (3+(u^2)⁻¹^2)*(u^4*d) = (3*u^4+1)*d := by field_simp
  exact lt_of_le_of_lt (by linarith only [h2,h3,h4])
    (mul_lt_mul_of_pos_left hf (show 0 < 3+(u^2)⁻¹^2 by positivity))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S : ℝ} {M : Masses} {Q V W : Bodies E} {b : E}

theorem Flight.early_order {ι : Type*} [Fintype ι] [Nonempty ι] {D : Euler ι}
    {P R : Path E} (H : Flight D T P) (G : Flight D S R)
    (hs : S < T) (hx : R.x S = P.x T) (hy : R.y S = P.y T)
    (he : P.h D T ≤ 0) (hd : -(P.h D T)*T ≤ P.radial T) :
    P.h D T < R.h D S := by
  obtain ⟨u,hu,h⟩ := longer_root hs G.time
  obtain ⟨h₁,_,h₂⟩ := H.compare_scale G hu h hx hy
  have ha := mul_nonneg (neg_nonneg.mpr he) H.time.le
  have hk := scale_sign hu ha hd h₁
  by_contra! hn
  have hl := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn (sq_nonneg u)) H.time.le
  simp only [div_eq_mul_inv] at h₂ hk hl
  linarith only [h₂,hk,hl]

theorem Collapse.early_order (H : Collapse M Q b T V) (G : Collapse M Q b S W)
    (hs : S < T) (he : M.energyOf Q V ≤ 0)
    (hd : -(M.energyOf Q V)*T ≤ M.inward Q V) :
    M.energyOf Q V < M.energyOf Q W := by
  obtain ⟨F,h⟩ := M.exists_euler
  obtain ⟨P,H',hx,hy,hv⟩ := H.project h
  obtain ⟨R,G',hx',hy',hw⟩ := G.project h
  obtain ⟨a,c⟩ := launch_values (D := F.frame) hx hy
  have a' := (launch_values (D := F.frame) hx' hy').1
  simp only [M.energy_eq h,M.inward_eq h,hv,hw,a,c,a'] at he hd ⊢
  exact H'.early_order G' hs (hx'.trans hx.symm) (hy'.trans hy.symm) he hd

end ThreeBody
