module

public import ThreeBody.SpatialLiftCriterion
public import ThreeBody.SpaceFlyoutCoulombImpactTiltResult

/-! # Exactly two full histories through order 19 and one each at 20 -/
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
variable {x y d A B w : E} {e ι : ℝ}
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

/-- When two matching histories first separate, each becomes unique
among *all* launches with the given totals, including launches with
other masses and gravity constants. -/
structure SplitAt (x y : Trial t) (n : ℕ) : Prop where
  two : x.ExactlyTwo y n
  separate : ¬x.agrees y (n+1)
  left : x.Identified (n+1)
  right : y.Identified (n+1)

theorem at_first_difference {x y : Trial t} (hn : 16 ≤ n)
    (hx : x.hit) (h : x.matched y n) (hd : ¬x.agrees y (n+1)) : SplitAt x y n := by
  have ht := h.exactly hn hx (fun he => hd (he.all_orders _))
  refine ⟨ht,hd,?_,?_⟩
  · intro z hz
    exact (ht.2.2.2.2 z (hz.mono (Nat.le_succ n))).resolve_right
      (fun he => hd (hz.1.trans (he.all_orders _).symm))
  intro z hz
  exact (ht.2.2.2.2 z (h.trans (hz.mono (Nat.le_succ n)))).resolve_left
    (fun he => hd ((he.all_orders _).trans hz.1.symm))

namespace Pair
open Tilted (RunAt Difference)

def trial (h : RunAt M P V f t) : Trial t := ⟨M,P,V,univ,f,h.maximal,mem_univ t⟩

lemma count (h : RunAt M P V f t) (k : RunAt N Q W g t)
    (hd : Difference (inertiaAt M f) (inertiaAt N g) t) :
    SplitAt (trial h) (trial k) 19 := by
  have hc : (trial h).hit := (labels_split f t).mpr (Or.inl h.contact.zero)
  have hs : spinSquare N Q W=spinSquare M P V := by
    rw [spinSquare,spinSquare,h.same_spin,k.same_spin]
  exact at_first_difference (by decide) hc
    ⟨hd.same,k.same_energy.trans h.same_energy.symm,hs⟩ hd.split

/-- Different mass triples, equal positive energy and equal nonzero
angular momentum vector. Both motions exist on the entire real line
with binary regularization. Order 19 leaves exactly two candidates.
In this example order 20 identifies each orbit. -/
theorem nineteen (G : ℝ) (hG : 0<G) :
    ∃ M N : Masses, M.G=G ∧ N.G=G ∧
      M.m₃<M.m₁ ∧ M.m₁<M.m₂ ∧ 5*M.m₃<M.m₂ ∧
      N.m₃<N.m₁ ∧ N.m₁<N.m₂ ∧ N.m₂<2*N.m₃ ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V f Q W g,
        ∃ (h : RunAt M P V f t) (k : RunAt N Q W g t),
          0<M.energyOf P V ∧ total M P V≠0 ∧
          Difference (inertiaAt M f) (inertiaAt N g) t ∧
          SplitAt (trial h) (trial k) 19 := by
  obtain ⟨M,N,hg,hg',h₁,h₂,h₃,h₄,h₅,h₆,_,he⟩ := Tilted.order_nineteen G hG
  refine ⟨M,N,hg,hg',h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  filter_upwards [he] with t ht
  obtain ⟨P,V,f,Q,W,g,h,k,hd⟩ := ht
  exact ⟨P,V,f,Q,W,g,h,k,by rw [h.same_energy];exact Tilted.energy_pos,
    by rw [h.same_spin];exact Tilted.angular_ne,hd,count h k hd⟩

end Pair

end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
