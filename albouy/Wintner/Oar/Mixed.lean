module

public import Oar.Reduction
public import Oar.Rule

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


lemma varied_mixed (h : g∈bins m u) (w : mixed g) :
    L.Holds (gradient m u Z₀ J₀ Y₀ g) := by
  apply hold p.pitch.hY p.pitch.hX p.base
  intro σ
  obtain ⟨r,t₁,t₂⟩ := complex_root w
  have v := p.one_number d.first d p.diffNormal (p.diffY d.first d.base d.flat) σ h t₁ t₂
  obtain ⟨r₁,s₁,_,e⟩ := p.slopes h w
  have a₁ (i j) (f : tag m u i j=g) : X₀ j-X₀ i=r₁*(Z₀ j-Z₀ i) := (e i j f).1
  have a₂ (i j) (f : tag m u i j=g) : angle (force m u) x j-angle (force m u) x i =
      (1+k*r₁)*(Z₀ j-Z₀ i) := by
    rw [add_mul,one_mul,mul_assoc,←a₁ i j f]
    unfold offset layer
    ring
  have g := p.resolved d.first d.base d.flat
  change aeval r (number σ m u (L.res b) x y _) = 0 at v
  rw [number,size_form g u a₁,size_form g u a₁,size_form g (force m u) a₂,
    size_form g (force m u) a₂] at v
  exact (extinction t₁ t₂ v).1

lemma recovered_mixed (h : g∈bins m u) (w : mixed g) :
    L.Holds (rows m u g J₀) := by
  obtain ⟨r,t⟩ := p.mixed_metric h w
  exact contracted (p.varied_mixed d h w) (secondMoment t)

end Mode

end Oar
