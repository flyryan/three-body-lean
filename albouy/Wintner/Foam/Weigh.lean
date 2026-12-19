module

public import Foam.Surf

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
local notation "D" => dye m u g

variable {f h l : ℝ → V ℝ} {a a' b' : V dp} {ω : ps}
lemma JetV.cross (m : JetV ω f a) (p : JetV ω h a') :
    JetV ω (fun t => f t ⨯₃ h t) (a ⨯₃ a') := by
  intro i
  fin_cases i
  · exact ((m 1).mul (p 2)).sub ((m 2).mul (p 1))
  · exact ((m 2).mul (p 0)).sub ((m 0).mul (p 2))
  exact ((m 0).mul (p 1)).sub ((m 1).mul (p 0))

lemma JetV.det (m : JetV ω f a) (p : JetV ω h a') (r : JetV ω l b') :
    Lifted ω (fun t => tri (f t) (h t) (l t)) (tri a a' b') :=
  m.dot (p.cross r)

lemma weighted_jet {ω : ps} {x y z a b c p q r u v w : ℝ → V ℝ}
    {X Y Z A B C P Q R U V W : Tilt.V dp}
    (hx : JetV ω x X) (hy : JetV ω y Y) (hz : JetV ω z Z)
    (ha : JetV ω a A) (hb : JetV ω b B) (hc : JetV ω c C)
    (hp : JetV ω p P) (hq : JetV ω q Q) (hr : JetV ω r R)
    (hu : JetV ω u U) (hv : JetV ω v V) (hw : JetV ω w W) :
    Lifted ω (fun t => weighted (1/t) (x t) (y t) (z t) (a t) (b t) (c t)
      (p t) (q t) (r t) (u t) (v t) (w t))
      (weighted 0 X Y Z A B C P Q R U V W) := by
  have s := (((((hu.det hb hz).add (ha.det hv hz)).add (hu.det hy hc)).add
    (ha.det hy hw)).add (hx.det hv hc)).add (hx.det hb hw)
  have i := (Lifted.nat ω 5).mul (((hp.det hb hc).add (ha.det hq hc)).add (ha.det hb hr))
  have t : Lifted ω (fun t : ℝ => 1/t) (0:dp) :=
    Lifted.shift _ (head_const 1) (qC 1).pack
  have j := ((Lifted.nat ω 2).mul t).mul (((hp.det hq hz).add (hp.det hy hr)).add (hx.det hq hr))
  simpa only [weighted,Nat.cast_ofNat] using (s.add i).add j

end Foam
