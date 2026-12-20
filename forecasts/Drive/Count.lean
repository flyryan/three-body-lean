module

public import Drive.Rows
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
namespace Drive
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Seven (masses)
open Ephem
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {a b c d e k s t T u v l h r p q x y σ ε θ θ₀ : ℝ} {i j : ℕ}

variable {R:ℝ→ℝ} {τ:ℕ→ℝ}

structure Report (R:ℝ→ℝ) : Prop where
  stations : (Critical R).ncard = 2158
  peaks : (Maximum R).ncard = 1079
  valleys : (Minimum R).ncard = 1079
  high : ∀ t∈Maximum R, R t∈Ioo 1.0976 1.0999
  low : ∀ t∈Minimum R, R t∈Ioo 0.00519 0.00730
  order : ∃ τ, Table R τ ∧ StrictMonoOn τ (Iio 2158) ∧
    Critical R=range (fun i:Fin 2158=>τ i) ∧
    Maximum R=range (fun i:Fin 1079=>τ (2*i.val)) ∧
    Minimum R=range (fun i:Fin 1079=>τ (2*i.val+1))

theorem Table.count (g:Table R τ):Report R:=by
  have h:Function.Injective (fun i:Fin 2158=>τ i):=by
    intro i j ht
    exact Fin.ext (g.ordered.injOn i.isLt j.isLt ht)
  have h₁:Function.Injective (fun i:Fin 1079=>τ (2*i.val)):=by
    intro i j e
    have v:=g.ordered.injOn (show 2*i.val<2158 by omega)
      (show 2*j.val<2158 by omega) e
    exact Fin.ext (by omega)
  have h₂:Function.Injective (fun i:Fin 1079=>τ (2*i.val+1)):=by
    intro i j e
    have v:=g.ordered.injOn (show 2*i.val+1<2158 by omega)
      (show 2*j.val+1<2158 by omega) e
    exact Fin.ext (by omega)
  refine ⟨?_,?_,?_,?_,?_,τ,g,g.ordered,g.criticals,g.maxima,g.minima⟩
  · rw [g.criticals,Set.ncard_range_of_injective h,Nat.card_fin]
  · rw [g.maxima,Set.ncard_range_of_injective h₁,Nat.card_fin]
  · rw [g.minima,Set.ncard_range_of_injective h₂,Nat.card_fin]
  · rw [g.maxima]
    rintro _ ⟨i,rfl⟩
    exact g.peak i i.isLt
  rw [g.minima]
  rintro _ ⟨i,rfl⟩
  exact g.base i i.isLt

end Drive
