module

public import Moor.Race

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
open Quay
variable {U V:Mat} {Z:Path} {x y:ℝ}
structure Shift (n:ℕ) (A B C P H T E:ps) : Prop extends Coefficients A B C where
  line : Jetty.gap A B*P=Jetty.first A B C*H+2*(T-E)
  power : δ P=(pc (n/3:ℝ)+(2-2*A))*P+T
  angle : δ H=(pc (n/3:ℝ)+(1+2*(C-A)))*H-P

def impulse (Z:Path) (t:ℝ) := t^3*ang Z t
def slope (Z:Path) (f g:ℝ→ℝ) (t:ℝ) := t^3*bend Z f g t

variable (d:Station U V Z A B C₀ E F x a b)
include d

lemma repel (u:Quay.Pair Z) (h:Erased (tide Z) n) :
    Erased (impulse Z) n ∧
    δ (row (impulse Z) n)=(pc (n/3:ℝ)+(2-2*A))*row (impulse Z) n+row (tide Z) n:=by
  have r:=((Brine.fixed 2).sub ((Brine.fixed 2).mul d.inner))
  simp only [map_ofNat] at r
  have i:All (impulse Z):=d.momentum
  have w:Jetty.Flow (impulse Z) (fun s=>(2-2*radial Z s)*impulse Z s+tide Z s):=by
    refine (Jetty.Flow.cubic.mul u.ang).congr ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with s k
    unfold impulse;field_simp;ring
  have y:0<cc (2-2*A):=by rw [map_sub,map_mul,map_ofNat,ray_zero d.r₁];norm_num
  have e:=delay r i d.binary.all w y h
  exact ⟨e,forced r i d.binary.all w e⟩

lemma peak (r:Bent U Z f g) (h:Erased (impulse Z) n)
    (i:All (slope Z f g)) :
    Erased (slope Z f g) n ∧
    δ (row (slope Z f g) n)=(pc (n/3:ℝ)+(1+2*(C₀-A)))*row (slope Z f g) n-row (impulse Z) n:=by
  obtain ⟨D,w⟩:=d.slope.read
  have v:=((Brine.fixed 1).add ((Brine.fixed 2).mul ((d.back.sub d.inner).add
    (w.mul (d.stillness r)))))
  simp only [mul_zero,add_zero,map_ofNat,map_one] at v
  have q:All (impulse Z):=d.momentum
  have z:=((Brine.fixed (-1)).mul (Moor.head q)).all
  have c:Jetty.Flow (slope Z f g)
      (fun s=>(1+2*((rear U Z s-radial Z s)+U.b s*bend Z f g s))*slope Z f g s+
        (-1)*impulse Z s):=by
    refine (Jetty.Flow.cubic.mul r.rate).congr ?_
    filter_upwards with s;unfold slope impulse;ring
  have y:0<cc (1+2*(C₀-A)):=by
    rw [map_add,map_one,map_mul,map_ofNat,map_sub,ray_zero d.r₁,ray_zero d.r₃];norm_num
  have b₁:=delay v i z c y (n:=n) (by intro j o;rw [row_scale _ q,h _ o,mul_zero])
  refine ⟨b₁,?_⟩
  have e:=forced v i z c b₁
  rwa [row_scale _ q,map_neg,map_one,neg_one_mul,←sub_eq_add_neg] at e

end Moor
