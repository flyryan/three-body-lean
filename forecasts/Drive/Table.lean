module

public import Drive.Portion
public import Drive.Sweep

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

/-- A table of all 2158 extrema. No condition is imposed on the entries beyond it. -/
structure Table (R:ℝ→ℝ) (atIndex:ℕ→ℝ) : Prop where
  time : ∀ i<2158, atIndex i∈Ioo 72 1000
  close : ∀ i<2158, |atIndex i-forecast i|<0.024
  turn : ∀ i<2158, Turn R (signAt i) (boundary i) (boundary (i+1)) (atIndex i)
  peak : ∀ i<1079, R (atIndex (2*i))∈Ioo 1.0976 1.0999
  base : ∀ i<1079, R (atIndex (2*i+1))∈Ioo 0.00519 0.00730

lemma Span.table (h:Span f):∃ τ,Table (rangeAt f) τ:=by
  choose! τ w using (show ∀ i<2158, ∃ t, Passage (signal f (signAt i))
    (boundary i) (boundary (i+1)) t from fun i hi=>h.portion hi)
  have z (i:ℕ) (hi:i<2158) := h.zero (tags h.inputs i)
    (duration hi (Ioo_subset_Icc_self (w i hi).interior))
    (short (Ioo_subset_Icc_self (w i hi).interior)) (w i hi).zero
  have e (i:ℕ) (hi:i<2158) := extremal h
    (duration hi (Ioo_subset_Icc_self (w i hi).interior)) (z i hi).2
  refine ⟨τ,fun i hi=>(central_time hi (z i hi).1).2,
    fun i hi=>(central_time hi (z i hi).1).1,?_,?_,?_⟩
  · exact fun i hi=>h.crossed (duration hi) (by unfold signAt;exact pow_ne_zero _ (by norm_num)) (w i hi)
  · exact fun i hi=>(e (2*i) (by omega)).1 (sign_even i)
  exact fun i hi=>(e (2*i+1) (by omega)).2 (sign_odd i)

end Drive
