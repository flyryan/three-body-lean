module

public import Horizon.Fourth
public import Horizon.Leading
public import Horizon.Shift

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {m : Label → ℝ} {I : Set ℝ} {q v : ℝ → Row Label ℝ}
  {u b : Row Label ℝ} {n x y : V ℝ}

/-- Rescale the determinant derivative before taking the highest logarithms. -/
def weighted {R : Type} [CommRing R] (t : R) (x y z a b c p q r u v w : V R) : R :=
  tri u b z + tri a v z + tri u y c + tri a y w + tri x v c + tri x b w +
    5*(tri p b c + tri a q c + tri a b r) +
    2*t*(tri p q z + tri p y r + tri x q r)

lemma balance {t : ℝ} (ht : t≠0)
    (x y z a b c p q r u v w : V ℝ) :
    weighted (1/t) (t⁻¹ • x) (t⁻¹ • y) z a b (t • c)
      (t^2 • p) (t^2 • q) (t^3 • r) (t^3 • u) (t^3 • v) (t^4 • w) =
      t^3*drift2 x y z a b c p q r u v w := by
  simp only [weighted,tri_mul₁,tri_mul₂,tri_mul₃,drift2,dd,cd]
  field_simp
  ring

lemma head_nat (k : ℕ) : Head (fun _ : ℝ => (k:ℝ)) (k:ps) := by
  simpa using head_const (k:ℝ)

lemma head_unit : Head (fun t : ℝ => 1/t) 0 :=
  (head_const (1:ℝ)).full.shift

lemma weighted_head {x y z a b c p q r u v w : ℝ → V ℝ}
    {X Y Z A B C P Q R U V W : Tilt.V ps}
    (hx : Leads x X) (hy : Leads y Y) (hz : Leads z Z)
    (ha : Leads a A) (hb : Leads b B) (hc : Leads c C)
    (hp : Leads p P) (hq : Leads q Q) (hr : Leads r R)
    (hu : Leads u U) (hv : Leads v V) (hw : Leads w W) :
    Head (fun t => weighted (1/t) (x t) (y t) (z t) (a t) (b t) (c t)
      (p t) (q t) (r t) (u t) (v t) (w t))
      (weighted 0 X Y Z A B C P Q R U V W) := by
  have s := (((((hu.det hb hz).add (ha.det hv hz)).add (hu.det hy hc)).add
    (ha.det hy hw)).add (hx.det hv hc)).add (hx.det hb hw)
  have i := (head_nat 5).mul (((hp.det hb hc).add (ha.det hq hc)).add (ha.det hb hr))
  have j := ((head_nat 2).mul head_unit).mul
    (((hp.det hq hz).add (hp.det hy hr)).add (hx.det hq hr))
  simpa only [weighted,Nat.cast_ofNat] using (s.add i).add j

lemma weighted_restrict {R : Type} [CommRing R] (x y a p q r u w : V R) (s : R) :
    weighted 0 x (s • y) y a y 0 p q r u (r+s • w) w =
      4*tri a y r + tri x y w := by
  have tri_zero₃ (d e : V R) : tri d e 0=0 := by rw [cycle,cycle,tri_zero]
  simp only [weighted,tri_mul₂,tri_add₂,diag3,zero_mul,mul_zero,tri_zero₃,
    add_zero]
  rw [anti a r y,anti a w y]
  ring

end Horizon
