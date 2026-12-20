module

public import Bravo.Passages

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
  {a b c d e k s t T R u v l h r : ℝ}
variable {B:Bounds M} {U A H p q m n w j ρ τ σ γ : ℝ}
variable {b₀ δ ε θ θ₀ :ℝ} {i j₀:ℕ}
lemma split (ht:t∈Icc (67:ℝ) (boundary i)):
    t=67 ∨ ∃ j < i,t∈Icc (boundary j) (boundary (j+1)):=by
  induction i with
  | zero => exact .inl (le_antisymm (ht.2.trans first.le) ht.1)
  | succ i ih =>
    by_cases y:t≤boundary i
    · rcases ih ⟨ht.1,y⟩ with a|⟨j,hj,h⟩
      · exact .inl a
      exact .inr ⟨j,Nat.lt_succ_of_lt hj,h⟩
    exact .inr ⟨i,Nat.lt_succ_self i,(lt_of_not_ge y).le,ht.2⟩

lemma covered (ht:t∈Icc (67:ℝ) 200):
    ∃ j<33, t∈Icc (boundary j) (boundary (j+1)):=by
  rcases split (i:=33) ⟨ht.1,ht.2.trans last.symm.le⟩ with rfl|q
  · exact ⟨0,by decide,first.le,first.symm.le.trans (mono (by decide) (by decide))⟩
  exact q


structure Table (R:ℝ→ℝ) (τ:ℕ→ℝ) : Prop where
  time : ∀ i<33, τ i∈Ioo 67 200
  close : ∀ i<33, |τ i-estimate i|<1.21
  turn : ∀ i<33, Drive.Turn R (sign i) (boundary i) (boundary (i+1)) (τ i)
  peak : ∀ i<16, R (τ (2*i+1))∈Ioo 12.37 12.96
  base : ∀ i<17, R (τ (2*i))∈Ioo (1/324) 0.295

lemma Span.table (h:Span f):∃ τ,Table (rangeAt f) τ:=by
  choose! τ w using (show ∀ i<33, ∃ t, Drive.Passage (signal f (sign i))
    (boundary i) (boundary (i+1)) t from fun i hi=>h.portion hi)
  have y (i:ℕ) (hi:i<33):=duration hi (Ioo_subset_Icc_self (w i hi).interior)
  have z (i:ℕ) (hi:i<33) := h.root hi (Ioo_subset_Icc_self (w i hi).interior) (w i hi).zero
  have e (i:ℕ) (hi:i<33) :=h.energy (y i hi)
  have k (i:ℕ) (hi:i<33) :=(h.trace.restrict (y i hi)).inside
  refine ⟨τ,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨lt_of_le_of_lt (by simpa using mono (Nat.zero_le i) hi.le)
      (w i hi).interior.1,lt_of_lt_of_le (w i hi).interior.2
      (by simpa using mono (show i+1≤33 by omega) le_rfl)⟩
  · intro i hi
    have q:=abs_lt.mp (z i hi).1
    unfold offset at q
    rw [estimate,abs_lt]
    constructor <;> linarith only [q.1,q.2]
  · intro i hi
    exact h.crossed (duration hi) (by unfold sign;exact pow_ne_zero _ (by norm_num)) (w i hi)
  · intro i hi
    have v:=(z (2*i+1) (by omega)).2
    rw [sign_odd] at v
    exact ⟨by linarith only [v,(e (2*i+1) (by omega)).2],(k (2*i+1) (by omega)).2⟩
  intro i hi
  have v:=(z (2*i) (by omega)).2
  rw [sign_even] at v
  refine ⟨?_,by linarith only [v,(e (2*i) (by omega)).1]⟩
  exact lt_of_eq_of_lt (by norm_num [Bounds.minimum,Flyout.floorRadius,outbound,system])
    (k (2*i) (by omega)).1

end Bravo
