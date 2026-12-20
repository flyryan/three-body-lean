module

public import Quay.Ray

@[expose] public section
noncomputable section
namespace Quay
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "fn" => (ℝ→ℝ)
variable {f g h k : fn} {A B C E F K H : ps} {x a b c : ℝ}
variable {X Y:Path} {i j o l f' g' i' j':fn}
variable {U V:Mat}
variable {Z:Path}
local notation "cc" => (PowerSeries.constantCoeff (R:=ℝ))

lemma shift_back (r:All (fun s=>s^3*f s)) : Read f 0 := by
  refine r.delay.congr ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s a
  field_simp

lemma solve (r:Read f A) (a:cc A≠0) (t:Read h H)
    (e:∀ᶠ s in atTop,f s*g s=h s) : ∃ B, Read g B ∧ A*B=H := by
  have b:=r.lim.eventually_ne a
  have g₁ : All g := fun n=>
    ((t.all n).div (r.all n) r.lim a).congr (by
      filter_upwards [b,e] with s i j
      rw [←j]; field_simp)
  obtain ⟨B,w⟩:=g₁.read
  exact ⟨B,w,(r.mul w).eq t e⟩

lemma vanish (r:Read f A) (a:cc A≠0) (t:Read h 0)
    (e:∀ᶠ s in atTop,f s*g s=h s) : Read g 0 := by
  obtain ⟨B,w,y⟩:=solve r a t e
  have z:A≠0:= by rintro rfl;exact a (map_zero cc)
  rwa [(mul_eq_zero.mp y).resolve_left z] at w

structure Station (U V:Mat) (Z:Path) (A B C E F:ps) (x a b:ℝ) : Prop where
  r₁ : Ray A (2/3) x
  r₂ : Ray B 1 a
  r₃ : Ray C 1 b
  inner : Read (radial Z) A
  outer : Read (front U Z) B
  back : Read (rear U Z) C
  scale : Read Z.R (pc (1/2)*A^2)
  still : Read (twist U Z) 0
  slope : All U.b
  lower : All Z.P
  upper : All (front V Z)
  momentum : All (fun s=>s^3*ang Z s)
  binary : Read (tide Z) E
  group : Read (twist V Z) F

namespace Station
variable (d:Station U V Z A B C E F x a b)
include d

lemma apart : Gap U Z := by
  filter_upwards [((d.inner.sub d.outer).lim.eventually_ne (diff_nonzero d.r₁ d.r₂))] with s t
  exact sub_ne_zero.mp t

lemma stillness (r:Bent U Z f g) : Read (bend Z f g) 0 := by
  have p : Read (fun s=>twist U Z s-ang Z s) 0:=by
    simpa using d.still.sub (shift_back d.momentum)
  apply vanish (d.inner.sub d.outer) (diff_nonzero d.r₁ d.r₂) p
  filter_upwards [r.agree] with s y;linarith

lemma block (r:Bent U Z f g) : Read (coeff U V Z (bend Z f g)) (3*(A-B)*(C-A)-pc (1/2)*A^2) := by
  obtain ⟨D,w⟩:=d.slope.read
  have e:All (fun s=>Z.P s-front V Z s):=fun n=>(d.lower n).sub (d.upper n)
  have l:=(((Brine.fixed 3).mul (d.inner.sub d.outer)).mul
    ((d.back.sub d.inner).add (w.mul (d.stillness r)))).add (e.delay.sub d.scale)
  simp only [mul_zero,add_zero,zero_sub,map_ofNat] at l
  rw [sub_eq_add_neg _ (pc (1/2)*A^2)]
  exact l

end Station

end Quay
