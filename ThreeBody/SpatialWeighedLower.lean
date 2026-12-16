module

public import ThreeBody.SpatialWeighedReal

/-! # Optimal adaptive measurement counts for each fixed set of prior data -/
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


namespace Weighed
open Sparse
variable {j : Data} {X Y Z : Trial t} {R' ℓ' : ℝ}
open MeasurementDimension
open Parameters (Sensor result query)
variable {r₀ : Prior} {m : ℕ} {F₀ : Sensor}
namespace Prior
variable {u₀ v₀ : Prior}

variable {x₀ y₀ : u₀.Point}
variable {U₀ : Set u₀.Point}


def Ambiguous (M : Masses) (u₀ : Prior) (t : ℝ) (F₀ : Sensor) (m : ℕ) :=
  ∃ k∈u₀.rows, ∃ (out : List ℝ) (c d : ℝ), c<d ∧
    ∀ v∈Icc c d, ∃ X : Trial t, u₀.Eligible M X ∧
      result F₀ (Parameters.signal X) m=out ∧ Parameters.signal X k=v

/-- A weaker goal than covering all observations at arbitrary collisions.
Only first collisions after precisely the stated delay have to be covered.
If spin is free or positive we can require complete nonzero-spin motions. -/
def FirstList (M : Masses) (u₀ : Prior) (t : ℝ) (F₀ : Sensor) (m : ℕ) :=
  ∀ X : Trial t, u₀.Eligible M X → ∃ S : Finset (Trial t),
    ∀ Y, u₀.Eligible M Y →
      result F₀ (Parameters.signal X) m=result F₀ (Parameters.signal Y) m →
        ∃ Z∈S, Z.same Y

lemma easier (h : Weighed.FiniteAt M u₀ t F₀ m) : u₀.FirstList M t F₀ m := by
  intro X hx
  obtain ⟨S,hs,hh⟩ := h X hx.1 ⟨hx.2.1.2.1,hx.2.2.1⟩
  refine ⟨S,fun Y hy hw => ?_⟩
  obtain ⟨Z,hz,he⟩ := hh Y ⟨hy.1.trans hx.1.symm,⟨hy.2.1.2.1,hy.2.2.1⟩,hw⟩
  refine ⟨Z,hz,?_⟩
  unfold Double.Trial.same
  rw [hs _ hz,hy.1]
  exact FixedOrbit.same he

theorem lower (hl : 0<ℓ) (hk : ℓ^3=9*gm M/2) (hv : u₀.Valid) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ m<u₀.rows.length, ∀ F₀ : Sensor, u₀.Smoothly M ℓ F₀ →
      u₀.Ambiguous M t F₀ m := by
  obtain ⟨B,h₀,h₁,h₂,h₃⟩ :=
    uniform hl hk (open_region M u₀) (inhabited M hv) (Set.Subset.refl _)
  filter_upwards [h₃] with t ht
  intro m hm F₀ hf
  obtain ⟨k,hk',out,c,d,hc,h⟩ := interval hl hk h₀ h₁ h₂ hm hf
  refine ⟨k,hk',out,c,d,hc,fun v hv => ?_⟩
  obtain ⟨x,hx,hh,he⟩ := h v hv
  obtain ⟨X,hX,hj⟩ := ht _ hx
  exact ⟨X,hX,by rwa [hj],by rwa [hj]⟩

theorem Ambiguous.continuum (h : u₀.Ambiguous M t F₀ m) :
    ∃ (k : ℕ) (out : List ℝ) (Z : ℝ → Trial t), k∈u₀.rows ∧
      (∀ v, u₀.Eligible M (Z v)) ∧ (∀ v, result F₀ (Parameters.signal (Z v)) m=out) ∧
      Function.Injective (fun v => Parameters.signal (Z v) k) ∧
      ∀ v w, (Z v).same (Z w) → v=w := by
  obtain ⟨k,hk,out,a,b,hab,hv⟩ := h
  obtain ⟨e⟩ := Cardinal.eq.mp
    ((Cardinal.mk_Ioo_real hab).trans Cardinal.mk_real.symm).symm
  choose Z hz using fun v : ℝ => hv (e v).val (Ioo_subset_Icc_self (e v).property)
  have hi : Function.Injective (fun v => Parameters.signal (Z v) k) := by
    intro v w h
    exact e.injective (Subtype.ext (((hz v).2.2.symm.trans h).trans (hz w).2.2))
  exact ⟨k,out,Z,hk,fun v => (hz v).1,fun v => (hz v).2.1,hi,
    fun _ _ he => hi ((term_jet _ _ _ _ _).mp (he.all_orders k) k le_rfl)⟩

theorem Ambiguous.infinite (h : u₀.Ambiguous M t F₀ m) : ¬u₀.FirstList M t F₀ m := by
  classical
  intro hs
  obtain ⟨k,out,Z,_,hZ,ho,hi,_⟩ := h.continuum
  obtain ⟨S,hS⟩ := hs (Z 0) (hZ 0)
  have hr (r : ℝ) : ∃ z : ↥S, z.val.same (Z r) := by
    obtain ⟨z,hz,he⟩ := hS (Z r) (hZ r) ((ho 0).trans (ho r).symm)
    exact ⟨⟨z,hz⟩,he⟩
  choose f hf using hr
  have hinj : Function.Injective f := by
    intro a b hab
    have hh := (hf a).all_orders k
    rw [hab] at hh
    exact hi ((term_jet _ _ _ _ _).mp (hh.symm.trans ((hf b).all_orders _)) k le_rfl)
  exact _root_.Infinite.not_finite (Finite.of_injective f hinj)

end Prior
end Weighed
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
