module

public import Quay.Station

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
namespace Station
variable (d:Station U V Z A B C E F x a b)
include d

lemma scale_rate (r:Pair Z) (p:Read (fun s=>s^3*ang Z s) H) : δ H=(2-2*A)*H+E := by
  have v:=((Brine.fixed 2).sub ((Brine.fixed 2).mul d.inner)).mul p
  have w:=v.add d.binary
  simp only [map_ofNat] at w
  refine commute p w ((Flow.cubic.mul r.ang).congr ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s h
  field_simp;ring

lemma bend_rate (r:Bent U Z f g) (p:Read (fun s=>s^3*ang Z s) H)
    (q:Read (fun s=>s^3*bend Z f g s) K) : δ K=(1+2*(C-A))*K-H := by
  obtain ⟨D,w⟩:=d.slope.read
  have v:=((Brine.fixed 1).add ((Brine.fixed 2).mul ((d.back.sub d.inner).add
    (w.mul (d.stillness r))))).mul q
  simp only [mul_zero,add_zero,map_ofNat,map_one] at v
  refine commute q (v.sub p) ((Flow.cubic.mul r.rate).congr ?_)
  filter_upwards with s;ring

lemma balance (r:Bent U Z f g) (m:Moves U V) (p:Read (fun s=>s^3*ang Z s) H) :
    ∃ K,Read (fun s=>s^3*bend Z f g s) K ∧ gap A B*H=Jetty.first A B C*K+2*(E-F) := by
  have v:=(((Brine.fixed 3).mul (d.inner.sub d.outer)).mul p).sub (d.binary.sub d.group)
  simp only [map_ofNat] at v
  have i:=diff_valid d.r₁ d.r₂ d.r₃
  have e:∀ᶠ s in atTop,coeff U V Z (bend Z f g) s*(s^3*bend Z f g s)=
      3*(radial Z s-front U Z s)*(s^3*ang Z s)-(tide Z s-twist V Z s) := by
    filter_upwards [r.balance m,eventually_gt_atTop (0:ℝ)] with s y t
    field_simp at y
    linear_combination -y
  obtain ⟨S,r₁,y⟩:=solve (d.block r) i v e
  refine ⟨S,r₁,?_⟩
  have u : 2*pc (1/2)=1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg pc (show (2:ℝ)*(1/2)=1 by norm_num)
  unfold Jetty.first gap
  linear_combination -2*y - A^2*S*u

theorem system (r:Bent U Z f g) (m:Moves U V) :
    ∃ H K,Coasting A B C H K E F := by
  obtain ⟨H,p⟩:=d.momentum.read
  obtain ⟨K,q,t⟩:=d.balance r m p
  exact ⟨H,K,rays d.r₁ d.r₂ d.r₃,t,d.scale_rate r.pair p,d.bend_rate r p q⟩

end Station

end Quay
