module

public import Moor.Normalize

@[expose] public section
noncomputable section
namespace Moor
open Set Filter Topology Brine Horizon Jetty
open scoped Classical Matrix ContDiff
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))
local notation "dc" => (PowerSeries.coeff (R:=ℝ) 1)
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {A B C₀ E F P Q T H : ps} {a b j c h t : ℝ}
variable {f g l z : ℝ→ℝ} {p q : Deck} {i n k m : ℕ}
variable {W U V x y z : ps}
local notation "hh" => (pc (1/2:ℝ))
lemma inv_third (a:Read f A)
    (b:Cubic g W (2*W*x) (W*y) (W*z))
    (e:∀ᶠ s in atTop,f s*f s*g s=1) :
    Cubic (fun s=>f s^3) (A^3) (-3*A^3*x)
      (hh*A^3*(15*x^2-3*y)) (hh*A^3*(-35*x^3+15*x*y-3*z)):=by
  have r:=branch a b e
  have h:=(r.prod r).prod r
  convert h using 1
  · funext; ring
  · ring
  · ring
  · linear_combination 3*A^3*x^2*twice
  linear_combination -(A^3*x^3)*twice

lemma cube_scale {j:ps}
    (a:Read f A) (b:Cubic g W (2*j*x) (j^2*y) z)
    (e:∀ᶠ s in atTop,f s*f s*g s=1) :
    Cubic (fun s=>f s^3) (A^3) (-3*j*A^5*x)
      (hh*j^2*A^5*(15*(A*x)^2-3*y))
      (hh*A^5*(j^3*(-35*A^4*x^3+15*A^2*x*y)-3*z)):=by
  have i:A*A*W=1:=by
    have k:=((a.mul a).mul b.start).eq (Brine.fixed 1) e
    rw [map_one] at k
    exact k
  have p:Cubic g W (2*W*(j*A^2*x)) (W*(j^2*A^2*y)) (W*(A^2*z)):=by
    convert b using 1
    · linear_combination 2*j*x*i
    · linear_combination j^2*y*i
    linear_combination z*i
  convert inv_third a p e using 1 <;> ring

end Moor
