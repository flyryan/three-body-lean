module

public import ThreeBody.SpatialShortThreshold
public import ThreeBody.SpatialImprintRecurrent

/-! # A sampling theorem over all compatible orbits and an application to escape -/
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

open Measurement
namespace Resolve

variable {X Y : Trial t} {m : ℕ}

/-- The list is implicit. It includes every compatible physical motion
with no restrictions on the masses, gravity or conserved quantities. -/
theorem ends (hX : X.hit) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      (∀ s∈Dates t δ, ∀ Y : Compatible X, s∈Y.val.life) ∧
      ∀ ε : ℝ, Measurement.Enough (Dates t δ) (Ends t δ) (fun _ => ε) (graph X) := by
  obtain ⟨S,_,hs,hw⟩ := Counts.all_contacts hX
  have hp (i j : ↥S) : i.val.size t=j.val.size t :=
    (center (hs _ i.property)).symm.trans (center (hs _ j.property))
  filter_upwards [finite_list (fun i : ↥S => i.val),self_mem_nhdsWithin] with δ hδ hd
  have hl (s : ℝ) (h₁ : s∈Dates t δ) (Y : Compatible X) : s∈Y.val.life := by
    obtain ⟨y,hy,he⟩ := hw _ Y.property
    exact (at_sample he (hδ.1 s h₁ ⟨y,hy⟩)).1
  have he : Samples (fun i : ↥S => i.val.size) t δ=Ends t δ := by
    ext s
    constructor
    · rintro (a|a|⟨_,a⟩)
      · exact Or.inl a
      · exact Or.inr a
      exact (a hp).elim
    rintro (a|a)
    · exact Or.inl a
    exact Or.inr (Or.inl a)
  refine ⟨hl,fun ε => ⟨ends_subset (le_of_lt hd),?_⟩⟩
  intro Y Z hg s ht
  obtain ⟨y,hy,h₁⟩ := hw _ Y.property
  obtain ⟨z,hz,h₂⟩ := hw _ Z.property
  have ho (a : ℝ) (ha : a∈Dates t δ) :
      |graph X Y a-graph X Z a| = |y.size a-z.size a| := by
    rw [(at_sample h₁ (hδ.1 a ha ⟨y,hy⟩)).2,(at_sample h₂ (hδ.1 a ha ⟨z,hz⟩)).2]
    rfl
  change |graph X Y s-graph X Z s| ≤ 2*ε
  rw [ho s ht]
  have h₃ := hδ.2 ε
  rw [he] at h₃
  refine h₃.2 ⟨y,hy⟩ ⟨z,hz⟩ ?_ s ht
  intro a ha
  exact (ho a (ends_subset (le_of_lt hd) ha)).symm.trans_le (hg a ha)

/-- If the full graph fixes the orbit, a single sufficiently accurate
nearby reading also fixes the orbit once the order-16 data are exact. -/
lemma identifies (h : Margin X m c) (hi : Impact.Identified X.mass X.start X.speed X.life X.path) :
    ∀ᶠ s in 𝓝[≠] t, ∀ Y : Trial t, X.agrees Y 16 →
      |X.size s-Y.size s| ≤ c*|s-t|^((m:ℝ)/3) → X.same Y := by
  filter_upwards [h] with s hs
  intro Y hy he
  have hx := (hs.2 ⟨X,X.refl _⟩ ⟨Y,hy⟩).mp he
  exact (hi Y.valid (regular_launch Y.valid) hx).orbit X.valid Y.valid
    (regular_launch X.valid) (regular_launch Y.valid)

/-- A bounded pair with recurrent collisions and a linearly escaping
third body is one case where the graph suffices. Only the reference
motion has to satisfy the outcome assumptions. -/
theorem recurrent (H : MaximalFlight M P V D f) (ht : t∈D)
    (hc : ¬Sundman.ordinary (f t)) (ho : Outcome D f) (hs : Contacts f) :
    ∃ (m : ℕ) (c : ℝ), 0<c ∧ ∀ᶠ s in 𝓝[≠] t,
      ∀ N Q W F g, MaximalFlight N Q W F g → t∈F →
        Jet 16 (inertiaAt M f) t (inertiaAt N g) t →
        |inertiaAt M f s-inertiaAt N g s| ≤ c*|s-t|^((m:ℝ)/3) →
        SameOrbit M N P V Q W D F f g := by
  let X : Trial t := ⟨M,P,V,D,f,H,ht⟩
  obtain ⟨m,hm⟩ := one_extra
  obtain ⟨c,hp,ha⟩ := hm X hc
  refine ⟨m,c,hp,?_⟩
  filter_upwards [identifies ha (recurrent_identified H ho hs)] with s h
  exact fun N Q W F g K hk => h ⟨N,Q,W,F,g,K,hk⟩

end Resolve
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
