module

public import ThreeBody.SpatialOddTestRealize

/-! # A symmetric and an asymmetric orbit indistinguishable by two odd coefficients -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A w : E} {e ι : ℝ}
open Flyout (innerMass left right)
open BoundedPair (binding)
open Axial
open Multipole
variable {v z : ℝ}
open Flyout (inner_pos left_pos right_pos)
open RadialPhase (instant)

variable {q L U K₀ T ξ θ α β γ R S : ℝ} {C : Masses}

namespace ContactSeries.Lift
variable {i : Data} {ℓ k G : ℝ}
open Shooting.Inclined (total vector_eq angular_vector)
open Double (Trial)


namespace OddTest
open Mirror
variable {j : Data} {X : Trial t}


variable {m : ℕ}

structure Rivals (G : ℝ) (m n : ℕ) (X Y : Trial t) : Prop where
  first : At G X
  second : At G Y
  masses : X.mass=Y.mass
  energy : X.energy=Y.energy
  vector : spinVector X=spinVector Y
  nonzero : spinVector X≠0
  size : Parameters.signal X 0=Parameters.signal Y 0
  cusp : Parameters.signal X 4=Parameters.signal Y 4
  zero₁ : Parameters.signal X m=0
  zero₂ : Parameters.signal X n=0
  all : ∀ k : ℕ, k%2=1 → Parameters.signal Y k=0
  different : ¬Reflects X
  symmetric : Reflects Y

/-- The odd orders can be chosen arbitrarily far out. The masses
of the two witnesses are the same but may depend on the two orders. -/
theorem rivals (hG : 0<G) (hs : 0<s) (hm : m%2=1) (hn : n%2=1) :
    ∃ X Y : Trial s, Rivals G m n X Y := by
  obtain ⟨i,hi,hv,hb,ha,hd⟩ := zeros hm hn
  obtain ⟨M,R,ℓ,hg,hL,h⟩ := hi.provide hG
  obtain ⟨t,⟨_,_,_,_,j⟩,⟨_,_,_,_,k⟩⟩ :=
    (h.and (Resolution.at_scale (compatible hi) (same_scale hL))).exists
  obtain ⟨l,hl,ht⟩ := Similarity.scale_exists hs j.run.positive
  obtain ⟨X,hX,h₁,hE,hS,hp⟩ := move j hv hl hs ht
  obtain ⟨Y,hY,h₂,hE',hS',hq⟩ := move k (active hv) hl hs ht
  have hall (k : ℕ) (hk : k%2=1) : Parameters.signal Y k=0 := by
    rw [hq,Similarity.change,symmetric i hk,mul_zero]
  rw [hg] at h₁ h₂
  refine ⟨X,Y,h₁,h₂,hX.trans hY.symm,?_,?_,?_,?_,?_,?_,?_,hall,?_,?_⟩
  · rw [hE,hE',same_energy hi]
  · rw [hS,hS',same_vector]
  · rw [hS]
    exact smul_ne_zero (inv_ne_zero hl.ne') (hi.angular_ne hv)
  · rw [hp,hq,Similarity.change,Similarity.change,(same_low hi).1]
  · rw [hp,hq,Similarity.change,Similarity.change,(same_low hi).2]
  · rw [hp,Similarity.change,ha,mul_zero]
  · rw [hp,Similarity.change,hd,mul_zero]
  · exact (broken h₁.1.2.2.2.1).mpr (by rw [hp];exact broken_scale hb hl)
  exact (Mirror.iff_test Y.valid Y.inside h₂.1.2.2.2.1).mpr
    ⟨hall 3 (by decide),hall 13 (by decide),hall 15 (by decide)⟩

lemma Rivals.distinct {Y : Trial t} (j : Rivals G m n X Y) : ¬X.same Y := by
  intro h
  apply (broken j.first.1.2.2.2.1).mp j.different
  have he (k : ℕ) (hk : k%2=1) : Parameters.signal X k=0 :=
    ((term_jet _ _ _ _ k).mp (h.all_orders k) k le_rfl).trans (j.all k hk)
  exact ⟨he 3 (by decide),he 13 (by decide),he 15 (by decide)⟩

end OddTest
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
