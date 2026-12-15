module

public import ThreeBody.SpaceFlyoutDichotomy

/-! # Four polynomial comparisons for negative-energy ejection -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

/-- The first two scores use the squared distances to the outsider.
p is the mass of the pair, n is G times total mass, h is the
magnitude of the negative energy and w is the sum of G times pair
mass products. V and D are the outer squared norm and radial dot
product, with the outer vector multiplied by p. -/
structure Four (p n h w ab ac V D : ℝ) : Prop where
  left : w^2 < h^2 * ab
  right : w^2 < h^2 * ac
  outward : 0 < D
  radial : (2*p*(w*D^2+n*p^2*V*h))^2 < (h*D^2)^2*V

lemma outside_sq {h w d : ℝ} (hh : 0 < h) (hw : 0 < w) (hd : 0 ≤ d) :
    w^2 < h^2*d^2 ↔ w/h < d := by
  rw [←mul_pow,sq_lt_sq₀ hw.le (mul_nonneg hh.le hd),div_lt_iff₀' hh]

lemma test_square {p n h w R q : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hh : 0 < h) (hw : 0 < w) (hr : 0 < R) (hq : 0 < q) :
    (2*p*(w*(p^2*q*R)^2+n*p^2*(p^2*R^2)*h))^2 <
      (h*(p^2*q*R)^2)^2 * (p^2*R^2) ↔
    0 < R-2*(w/h) ∧ 2*n/(R-2*(w/h)) < q^2 := by
  rw [←mul_pow,←mul_pow,sq_lt_sq₀ (by positivity) (by positivity)]
  have he : 2*p*(w*(p^2*q*R)^2+n*p^2*(p^2*R^2)*h) < h*(p^2*q*R)^2*(p*R) ↔
      2*n < q^2*(R-2*(w/h)) := by
    have hf : 0 < p^5*R^2*h := by positivity
    rw [← sub_pos, ← sub_pos (b:=2*n)]
    have hi : h*(p^2*q*R)^2*(p*R) - 2*p*(w*(p^2*q*R)^2+n*p^2*(p^2*R^2)*h) =
        p^5*R^2*h*(q^2*(R-2*(w/h))-2*n) := by field_simp; ring
    rw [hi,mul_pos_iff_of_pos_left hf]
  rw [mul_pow p R,he]
  constructor
  · intro hi
    have ha := pos_of_mul_pos_right ((mul_pos two_pos hn).trans hi) (sq_nonneg q)
    exact ⟨ha,(div_lt_iff₀ ha).mpr hi⟩
  rintro ⟨ha,hi⟩
  exact (div_lt_iff₀ ha).mp hi

lemma four_iff {p n h w a b R q : ℝ} (hp : 0 < p) (hn : 0 < n)
    (hh : 0 < h) (hw : 0 < w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ R) :
    Four p n h w (a^2) (b^2) (p^2*R^2) (p^2*q*R) ↔
    w/h < min a b ∧ 0 < R-2*(w/h) ∧ 0 < q ∧ 2*n/(R-2*(w/h)) < q^2 := by
  rw [lt_min_iff]
  constructor
  · intro hi
    have hr' := pos_of_mul_pos_right hi.outward
      (le_of_not_gt (fun hneg => hi.outward.not_ge (mul_nonpos_of_nonpos_of_nonneg hneg.le hr)))
    have hq := pos_of_mul_pos_right (pos_of_mul_pos_left hi.outward hr) (sq_nonneg p)
    have hs := (test_square hp hn hh hw hr' hq).mp hi.radial
    exact ⟨⟨(outside_sq hh hw ha).mp hi.left,(outside_sq hh hw hb).mp hi.right⟩,hs.1,hq,hs.2⟩
  rintro ⟨⟨hx,hy⟩,hd,hq,hs⟩
  have hr' := (mul_pos two_pos (div_pos hw hh)).trans (sub_pos.mp hd)
  exact ⟨(outside_sq hh hw ha).mpr hx,(outside_sq hh hw hb).mpr hy,
    mul_pos (mul_pos (pow_pos hp _) hq) hr',(test_square hp hn hh hw hr' hq).mpr ⟨hd,hs⟩⟩

end Ejection
end Tidal

end ThreeBody.Space
