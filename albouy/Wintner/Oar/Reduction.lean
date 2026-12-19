module

public import Oar.Companion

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


open Shadow
variable {D : ι→ℝ}

lemma secondMoment
    (d : ∀ i j, tag m u i j=g → len (u j-u i)^2=
      r*((Z j-Z i)*(Y j-Y i))) (i : ι) :
    rows m u g D i=r * gradient m u Z D Y g i := by
  simp only [rows,actOn,sliceSum,oneBin,interaction,gradient,basket,bias,Sail.pairs,product,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : tag m u i j=g
  · simp only [e,ite_true]
    by_cases z : len (u j-u i)=0
    · simp [z]
    field_simp
    linear_combination (m j*(D j-D i))*(d i j e)
  simp only [e,ite_false,mul_zero]

namespace Mode
variable (p : Mode m u b L x y z k a c)
include p

lemma metric (i j : ι) : len (u j-u i)^2 =
    (angle u x j-angle u x i)^2+(angle u y j-angle u y i)^2 := by
  obtain ⟨h,_,_⟩ := p.coordinate p.pitch.disjoint i j
  rwa [tall,diff] at h

lemma mixed_metric (h : g∈bins m u) (w : mixed g) :
    ∃ r : ℝ, ∀ i j, tag m u i j=g →
      len (u j-u i)^2=r*((offset m u x k j-offset m u x k i)*(angle u y j-angle u y i)) := by
  obtain ⟨r,t,d,e⟩ := p.slopes h w
  refine ⟨(r^2+t^2)/t,fun i j a=>?_⟩
  rw [p.metric,(e i j a).1,(e i j a).2]
  field_simp

end Mode

end Oar
