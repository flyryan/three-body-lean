module

public import ThreeBody.SpatialShortSparse
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterBatchNineteen

/-! # Attainment and lower bounds on the largest possible list of physical orbits -/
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


namespace Trials

open Counts Program.ProofBox.Cluster
variable {m k q : ℕ} {X : Trial t}

/-- Every admissible contact record at order n has at most k complete
orbit representatives. No masses or conserved quantities are supplied. -/
def Caps (n k : ℕ) : Prop := ∀ {t : ℝ} (X : Trial t), X.hit → Covered X n k

lemma thin (h : Covered X n k) (hle : n≤m) : Covered X m k := by
  classical
  obtain ⟨S,hs,hq,hc⟩ := h
  refine ⟨S.filter (fun Y => X.agrees Y m),(Finset.card_filter_le _ _).trans hs,
    fun _ he => (Finset.mem_filter.mp he).2,?_⟩
  intro Y hY
  obtain ⟨Z,hZ,he⟩ := hc Y (hY.mono hle)
  exact ⟨Z,Finset.mem_filter.mpr ⟨hZ,hY.trans (he.all_orders m).symm⟩,he⟩

lemma Caps.monotone (h : Caps n k) (hle : n≤m) : Caps m k :=
  fun X hx => thin (h X hx) hle

lemma upper (hn : 16≤n) : Caps n 120 :=
  fun _ hx => thin (all_contacts hx) hn

/-- The least uniform bound exists for every order from sixteen on.
It is attained on at least one binary collision. -/
theorem extremal (hn : 16≤n) :
    ∃ k, 0<k ∧ k≤120 ∧ IsLeast {r | Caps n r} k ∧
      ∃ (t : ℝ) (X : Trial t), X.hit ∧ Covered X n k ∧
        ∀ j, Covered X n j → k≤j := by
  classical
  have hex : ∃ k, Caps n k := ⟨_,upper hn⟩
  let k := Nat.find hex
  have hk : Caps n k := Nat.find_spec hex
  have hmin (r : ℕ) (hr : Caps n r) : k≤r := Nat.find_min' hex hr
  have hp : 0<k := by
    obtain ⟨_,Z,hZ⟩ := (Continuum.continuum Example.system rfl
      (one_pos : (0:ℝ)<1) (one_pos : (0:ℝ)<1) 0 0).exists
    have hz : (Z 0).hit := (labels_split _ _).mpr (Or.inl (hZ.physical 0).pair)
    obtain ⟨S,hs,_,hc⟩ := hk _ hz
    obtain ⟨Y,hY,_⟩ := hc _ ((Z 0).refl n)
    exact (Finset.card_pos.mpr ⟨Y,hY⟩).trans_le hs
  refine ⟨k,hp,hmin _ (upper hn),⟨hk,fun _ h => hmin _ h⟩,?_⟩
  by_contra! he
  have hc : Caps n (k-1) := by
    intro t X hx
    obtain ⟨j,⟨S,hs,hr,hu⟩,hj⟩ := he t X hx (hk X hx)
    exact ⟨S,by omega,hr,hu⟩
  have := hmin _ hc
  omega

lemma cardinal {G : ℝ} (hh : Batch.Multiple q m G) (hq : 0<q)
    (hn : n≤m) (h : Caps n k) : q≤k := by
  classical
  obtain ⟨t,u,_,_,_,_,_,agree,diff,_⟩ := hh
  let y := fun a => (u a).hit.trial
  let a : Fin q := ⟨0,hq⟩
  have ha : (y a).hit := (labels_split _ _).mpr (Or.inl (u a).hit.hit)
  obtain ⟨S,hs,_,hc⟩ := h (y a) ha
  have hf (r : Fin q) : ∃ z : ↥S, z.val.same (y r) := by
    obtain ⟨z,hz,he⟩ := hc (y r) ((agree a r).mono hn)
    exact ⟨⟨z,hz⟩,he⟩
  choose f hg using hf
  have hi : Function.Injective f := by
    intro r s he
    have hh := (hg r).all_orders (m+1)
    rw [he] at hh
    exact Classical.byContradiction fun h => diff r s h (hh.symm.trans ((hg s).all_orders _))
  have hq' := Fintype.card_le_of_injective f hi
  simpa using hq'.trans (show Fintype.card ↥S≤k from by simpa using hs)


end Trials
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
