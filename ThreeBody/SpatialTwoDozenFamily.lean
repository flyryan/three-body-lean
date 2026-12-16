module

public import ThreeBody.SpatialTwoDozenCompare

/-! # One common large coefficient and first date for twenty-four actual launches -/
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


namespace Many
open Weighed
variable {j : Data} {X Y : Trial t} {B H D₀ V₀ x₀ y₀ a₀ ε : ℝ}
variable {h₁ h₂ h₃ : Bool}

abbrev Charts (M : Masses) := ∀ k : Fin 3, Units (system M k)

def point (u₀ : Charts M) (ε T : ℝ) (k : Label) : Data :=
  (u₀ k.1).datum ε T k.2

def Complete (u₀ : Charts M) (ε T : ℝ) :=
  ∀ k : Label, (u₀ k.1).Ready ε T k.2

lemma complete (u₀ : Charts M) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ T in atTop, Complete u₀ ε T := by
  unfold Complete
  simp only [eventually_all]
  exact fun k => (u₀ k.1).late_ready k.2

variable {u₀ : Charts M}

lemma first (h : Complete u₀ ε T) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ X : Label → Trial t, ∀ k, Realizes M (point u₀ ε T k) (X k) := by
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k : Label, ∃ X : Trial t, Realizes M (point u₀ ε T k) X :=
    eventually_all.mpr fun k => launch (u₀ k.1) _ (h k)
  filter_upwards [ht] with t j
  exact Classical.axiomOfChoice j

lemma inject_extra (h : Complete u₀ ε T) (he : 0<ε) (hm : Different M) :
    Function.Injective (fun k => extra (point u₀ ε T k)) := by
  rintro ⟨k,b⟩ ⟨j,c⟩ hu
  have hk : (u₀ k).cusp=(u₀ j).cusp :=
    congrArg (fun s : Mark => s.2.1) hu
  have hd : k=j := distinguish hm
    (by change Channel.signature (system M k)=Channel.signature (system M j)
        rw [←(u₀ k).cube_cusp,←(u₀ j).cube_cusp,hk])
  subst j
  have hb : b=c := (u₀ k).inject he (unequal hm k) (h (k,b)) (h (k,c))
    (congrArg Prod.fst hu) (congrArg (fun s : Mark => s.2.2.1) hu)
    (congrArg (fun s : Mark => s.2.2.2) hu)
  rw [hb]

end Many
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
