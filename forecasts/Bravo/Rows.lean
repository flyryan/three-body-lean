module

public import Bravo.Table
public import Mathlib.Data.Set.Card

@[expose] public section
noncomputable section
namespace Bravo
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Ephem
open Newton.Pythagoras
open Search (realize point)
open Flyout (left right left_pos right_pos)
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3}
  {D : Set ℝ} {X Y:ℝ→E} {x y W:E}
  {a b c d e k s t T u v l h r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ σ γ : ℝ}
variable {b₀ δ ε θ θ₀ :ℝ} {i j₀:ℕ}
variable {R:ℝ→ℝ} {τ:ℕ→ℝ}

def Maximum (R:ℝ→ℝ) := {t∈Icc (67:ℝ) 200|IsLocalMax R t}
def Minimum (R:ℝ→ℝ) := {t∈Icc (67:ℝ) 200|IsLocalMin R t}
def Critical (R:ℝ→ℝ) := {t∈Icc (67:ℝ) 200|deriv R t=0}

lemma Table.ordered (g:Table R τ):StrictMonoOn τ (Iio 33):=by
  intro i hi j hj h
  exact (g.turn i hi).inside.2.trans_le ((mono h hj.le).trans (g.turn j hj).inside.1.le)

lemma Table.moment (g:Table R τ) (ht:t∈Critical R):∃ i<33,τ i=t:=by
  obtain ⟨i,hi,z⟩:=covered ht.1
  exact ⟨i,hi,((g.turn i hi).only z ht.2).symm⟩

lemma Table.at_peak (g:Table R τ) (hi:i<16):
    τ (2*i+1)∈ Maximum R ∧ ¬ IsLocalMin R (τ (2*i+1)):=by
  have v:=g.turn (2*i+1) (by omega)
  rw [sign_odd] at v
  exact ⟨⟨Ioo_subset_Icc_self (g.time _ (by omega)),v.upper.1⟩,v.upper.2⟩

lemma Table.at_base (g:Table R τ) (hi:i<17):
    τ (2*i)∈ Minimum R ∧ ¬ IsLocalMax R (τ (2*i)):=by
  have v:=g.turn (2*i) (by omega)
  rw [sign_even] at v
  exact ⟨⟨Ioo_subset_Icc_self (g.time _ (by omega)),v.lower.1⟩,v.lower.2⟩

lemma Table.criticals (g:Table R τ):
    Critical R=range (fun i:Fin 33=>τ i):=by
  ext t;constructor
  · intro h
    obtain ⟨i,hi,e⟩:=g.moment h
    exact ⟨⟨i,hi⟩,e⟩
  rintro ⟨i,rfl⟩
  exact ⟨Ioo_subset_Icc_self (g.time i i.isLt),(g.turn i i.isLt).zero⟩

lemma Table.maxima (g:Table R τ):
    Maximum R=range (fun i:Fin 16=>τ (2*i.val+1)):=by
  ext t;constructor
  · intro h
    obtain ⟨i,hi,rfl⟩:=g.moment ⟨h.1,h.2.deriv_eq_zero⟩
    rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
    · rw [←two_mul] at e;subst i
      exact ((g.at_base (i:=j) (by omega)).2 h.2).elim
    exact ⟨⟨j,by omega⟩,by change τ (2*j+1)=_;rw [e]⟩
  rintro ⟨i,rfl⟩
  exact (g.at_peak i.isLt).1

lemma Table.minima (g:Table R τ):
    Minimum R=range (fun i:Fin 17=>τ (2*i.val)):=by
  ext t;constructor
  · intro h
    obtain ⟨i,hi,rfl⟩:=g.moment ⟨h.1,h.2.deriv_eq_zero⟩
    rcases Nat.even_or_odd i with ⟨j,e⟩|⟨j,e⟩
    · exact ⟨⟨j,by omega⟩,by change τ (2*j)=_;congr 1;omega⟩
    subst i
    exact ((g.at_peak (i:=j) (by omega)).2 h.2).elim
  rintro ⟨i,rfl⟩
  exact (g.at_base i.isLt).1

structure Report (R:ℝ→ℝ) : Prop where
  stations : (Critical R).ncard = 33
  peaks : (Maximum R).ncard = 16
  valleys : (Minimum R).ncard = 17
  high : ∀ t∈Maximum R, R t∈Ioo 12.37 12.96
  low : ∀ t∈Minimum R, R t∈Ioo (1/324) 0.295
  order : ∃ τ, Table R τ ∧ StrictMonoOn τ (Iio 33) ∧
    Critical R=range (fun i:Fin 33=>τ i) ∧
    Maximum R=range (fun i:Fin 16=>τ (2*i.val+1)) ∧
    Minimum R=range (fun i:Fin 17=>τ (2*i.val))

theorem Table.count (g:Table R τ):Report R:=by
  have h:Function.Injective (fun i:Fin 33=>τ i):=by
    intro i j ht
    exact Fin.ext (g.ordered.injOn i.isLt j.isLt ht)
  have h₁:Function.Injective (fun i:Fin 16=>τ (2*i.val+1)):=by
    intro i j e
    have v:=g.ordered.injOn (show 2*i.val+1<33 by omega)
      (show 2*j.val+1<33 by omega) e
    exact Fin.ext (by omega)
  have h₂:Function.Injective (fun i:Fin 17=>τ (2*i.val)):=by
    intro i j e
    have v:=g.ordered.injOn (show 2*i.val<33 by omega)
      (show 2*j.val<33 by omega) e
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

end Bravo
