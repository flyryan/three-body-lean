module

public import Horizon.TwinVector

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Tilt Four
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "dp" => DualNumber ps
open TrivSqZeroExt

lemma weighted_twin {x y z a b c p q r u v w x' y' z' a' b' c' p' q' r' u' v' w' : ℝ → V ℝ}
    {X Y Z A B C P Q R U V W : Tilt.V dp}
    (hx : PairV x x' X) (hy : PairV y y' Y) (hz : PairV z z' Z)
    (ha : PairV a a' A) (hb : PairV b b' B) (hc : PairV c c' C)
    (hp : PairV p p' P) (hq : PairV q q' Q) (hr : PairV r r' R)
    (hu : PairV u u' U) (hv : PairV v v' V) (hw : PairV w w' W) :
    Twin (fun t => weighted (1/t) (x t) (y t) (z t) (a t) (b t) (c t)
      (p t) (q t) (r t) (u t) (v t) (w t))
      (fun t => weighted (1/t) (x' t) (y' t) (z' t) (a' t) (b' t) (c' t)
      (p' t) (q' t) (r' t) (u' t) (v' t) (w' t))
      (weighted 0 X Y Z A B C P Q R U V W) := by
  have s := (((((hu.det hb hz).add (ha.det hv hz)).add (hu.det hy hc)).add
    (ha.det hy hw)).add (hx.det hv hc)).add (hx.det hb hw)
  have i := (Twin.nat 5).mul (((hp.det hb hc).add (ha.det hq hc)).add (ha.det hb hr))
  have t : Twin (fun t : ℝ => 1/t) (fun t => 1/t) (0:dp) := Twin.same head_unit
  have j := ((Twin.nat 2).mul t).mul (((hp.det hq hz).add (hp.det hy hr)).add (hx.det hq hr))
  simpa only [weighted,Nat.cast_ofNat] using (s.add i).add j

lemma signal_twin {x y z a b c x' y' z' a' b' c' : ℝ → V ℝ}
    {X Y Z A B C : V dp} {D E : Kernel dp} {d e d' e' : ℝ → Kernel ℝ}
    (hd : PairK d d' D) (he : PairK e e' E)
    (hx : PairV x x' X) (hy : PairV y y' Y) (hz : PairV z z' Z)
    (ha : PairV a a' A) (hb : PairV b b' B) (hc : PairV c c' C) :
    Twin (fun t => signal (1/t) (d t) (e t) (x t) (y t) (z t) (a t) (b t) (c t))
      (fun t => signal (1/t) (d' t) (e' t) (x' t) (y' t) (z' t) (a' t) (b' t) (c' t))
      (signal 0 D E X Y Z A B C) :=
  weighted_twin hx hy hz ha hb hc (hd.action hx) (hd.action hy) (hd.action hz)
    ((hd.action ha).add (he.action hx)) ((hd.action hb).add (he.action hy))
    ((hd.action hc).add (he.action hz))

end Horizon
