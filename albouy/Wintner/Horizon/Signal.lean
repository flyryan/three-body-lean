module

public import Horizon.Mode
public import Horizon.Scale
public import Horizon.HeadAux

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

lemma signal_head {x y z a b c : ℝ → V ℝ}
    {X Y Z A B C : V ps} {D E : Kernel ps} {d e : ℝ → Kernel ℝ}
    (hd : Tracks d D) (he : Tracks e E)
    (hx : Leads x X) (hy : Leads y Y) (hz : Leads z Z)
    (ha : Leads a A) (hb : Leads b B) (hc : Leads c C) :
    Head (fun t => signal (1/t) (d t) (e t) (x t) (y t) (z t) (a t) (b t) (c t))
      (signal 0 D E X Y Z A B C) :=
  weighted_head hx hy hz ha hb hc (hd.action hx) (hd.action hy) (hd.action hz)
    ((hd.action ha).plus (he.action hx)) ((hd.action hb).plus (he.action hy))
    ((hd.action hc).plus (he.action hz))

theorem Separate.signal_zero (s : Separate m I q v u)
    (h : ∀ᶠ t in atTop, Flat (q t)) (x y z : V ℝ) :
    ∀ᶠ t in atTop,
    signal (1/t) (grav m (atScale q t)) (rate m (atScale q t) (v t))
      (row (atScale q t) x) (row (atScale q t) y) (row (q t) z)
      (row (v t) x) (row (v t) y) (t • row (v t) z)=0 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 h
  filter_upwards [s.late,eventually_gt_atTop T,eventually_gt_atTop 0] with t e u l
  have g := (lt_mem_nhds u).mono (fun r d => hT r (le_of_lt d))
  rw [signal_shift m q v l,balance l.ne',dynamics s.run e g x y z
    (jerk_d s.run e x) (jerk_d s.run e y) (jerk_d s.run e z),mul_zero]

lemma constV_scale (k : ℝ) (x : V ℝ) : constV (k • x)=pc k • constV x := by
  funext i
  simp [constV]

theorem Separate.identity_four (s : Separate m I q v u) (l : Gives m q u b)
    (h : ∀ᶠ t in atTop, Flat (q t)) (e : row u n=0) (x : V ℝ) {k : ℝ}
    (z : row u y=row b n) (a : row (force m u) y=k • row u y)
    {D E : Kernel ps} (hd : Tracks (fun t => grav m (atScale q t)) D)
    (he : Tracks (fun t => rate m (atScale q t) (v t)) E) :
    4*tri (constV (row u x)) (constV (row u y)) (act D (constV (row u y)))+
    tri (ribbon (row u x) (row (force m u) x)) (constV (row u y))
      (act E (constV (row u y)))=0 := by
  have w := (signal_head hd he (s.position_row x) (s.position_row y)
    (s.normal_row l e) (s.velocity_row x) (s.velocity_row y)
    (s.normal_derivative l e)).zero (s.signal_zero h x y n)
  have f : ribbon (row u y) (row (force m u) y)=(1-px*pc k) • constV (row u y) := by
    rw [ribbon,a,constV_scale,smul_smul,sub_smul,one_smul]
  rwa [f,←z,signal_restrict] at w

end Horizon
