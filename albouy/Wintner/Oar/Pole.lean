module

public import Oar.Mixed
public import Oar.Cancel
public import Oar.Radial

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}

open Shadow TrivSqZeroExt
variable {q' v' : ℝ → Row ι ℝ} {b' : Row ι ℝ} {n : V ℝ}

namespace Mode
variable (p : Mode m u b L x y z k a c)
include p


variable (d : Duo m I q v q' v' u b (L.project b))
include d
local notation "Y₀" => angle u y
local notation "X₀" => angle u x
local notation "Z₀" => offset m u x k
local notation "J₀" => angle (L.res b) x


lemma at_radial (h : rootTag k∈bins m u) (σ : Label→ι) :
    let T := cut σ (gradient m u X₀ J₀ Y₀ (rootTag k))
    tri T (cut σ X₀) (cut σ Y₀)=0 := by
  intro T
  let r := tri T (cut σ X₀) (cut σ Y₀)
  let e := Sail.trace σ m u J₀ Y₀ Y₀ (rootTag k)
  have wx (i j) (_ : tag m u i j=rootTag k) : X₀ j-X₀ i=1*(X₀ j-X₀ i) := by rw [one_mul]
  have wa (i j) (a : tag m u i j=rootTag k) : angle (force m u) x j-angle (force m u) x i=
      k*(X₀ j-X₀ i) := (p.radial_direction a).2
  have w : tri T (cut σ (angle (force m u) x)) (cut σ Y₀)=a*r := by
    rw [p.accel.read,tri_add₂,tri_mul₂,tri_mul₂,diag3,mul_zero,add_zero]
  have f := p.resolved d.first d.base d.flat
  have l : number σ m u (L.res b) x y (rootTag k) =
      Horizon.curve (rootTag k)*reduced k r (a*r) e := by
    rw [number,size_form f u wx,size_form f u wx,size_form f (force m u) wa,
      size_form f (force m u) wa,one_mul,one_mul]
    change atom r _ (k*r) _ e (rootTag k)=_
    rw [w,divide]
  apply at_pole p.unequal p.level_rate.1.ne (e:=e)
  exact cancel_two (branches d.first) (collect_zero d.first
    (p.rule d p.diffNormal (p.diffY d.first d.base d.flat) σ))
    h (at_root p.level_rate.1.ne) p.private_root l

lemma recovered_pole (h : rootTag k∈bins m u) :
    L.Holds (rows m u (rootTag k) J₀) := by
  have b : L.Holds (gradient m u X₀ J₀ Y₀ (rootTag k)) :=
    hold p.pitch.hY p.pitch.hX p.base (p.at_radial d h)
  let r := c/(k-a)
  have l : r≠0 := div_ne_zero p.pitch.tilt (sub_ne_zero.mpr p.unequal.symm)
  apply contracted b (r:=(r^2+1)/r)
  apply secondMoment
  intro i j k
  rw [p.metric,(p.radial_direction k).1]
  change (r*(Y₀ j-Y₀ i))^2 + (Y₀ j-Y₀ i)^2 = (r^2+1)/r*((r*(Y₀ j-Y₀ i))*(Y₀ j-Y₀ i))
  field_simp

end Mode

end Oar
