module

public import ThreeBody.SpatialRadialPast

/-! # Both endpoints and the full interval determined by the radial test -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Horizon

variable {x y : E} {Q V : Bodies E} {j L W h : ℝ}

open Steps
variable {δ ε : ℝ} {B A : Sphere} {m bits k₀ : ℕ} {l r' : ℚ} {back : Bool}

variable {X : Triple3} {i : Choices} {P : Plan} {D : Set ℝ} {f : ℝ → Triple3}

namespace RadialTime

variable {I K v ell y₀ : ℝ}

variable {C : Sundman.Arc}

/-- The explicit homothetic arc gives the *entire* maximal flight. -/
theorem FitsArc.domain (h : FitsArc M X V C u) (hx : Sundman.ordinary X) (ha : Aligned M X V)
    (H : MaximalFlight M X V D f) : D = span C (instant M X V) := by
  have he : M.energyOf X V < 0 := h.energy ▸ C.neg
  have h₀ : 0 ∈ span C (instant M X V) := h.time.symm ▸ h.start_span
  have hn : instant M X V - C.period ∉ D := by
    intro ht
    have hh := H.flight.laws _ ht
    have hl := tendsto_nhds_unique (hh.cont.tendsto.mono_left nhdsWithin_le_nhds)
      (h.past_end hx ha H)
    have hz := hh.apart
    rw [hl] at hz
    simp [Masses.spread,Masses.relative,diag] at hz
  refine Subset.antisymm ?_ (h.whole hx ha H).1
  intro t ht
  constructor
  · by_contra! hv
    exact hn (H.flight.interval.Icc_subset ht H.flight.origin ⟨hv,h₀.1.le⟩)
  by_contra! hv
  exact (attained_iff hx he H).mpr ha
    (H.flight.interval.Icc_subset H.flight.origin ht ⟨h₀.2.le,hv⟩)

/-- An exact time given directly in terms of the starting state. -/
def period (M : Masses) (X V : Triple3) :=
  2 * π * M.binding X * √(M.spread X) / (√(-2*M.energyOf X V))^3

lemma FitsArc.period_eq (h : FitsArc M X V C u) : period M X V = C.period := by
  have h₁ := C.speed
  have hs : √(-2 * M.energyOf X V) = C.l := by
    rw [← h.energy,Sundman.Arc.e,show -2 * (-(C.l ^ 2)/2) = C.l^2 by ring,
        Real.sqrt_sq h₁.le]
  rw [period,hs, mul_assoc (2*π),← h.gravity,C.half_period,C.elapsed_pi,Sundman.Arc.k]
  field_simp

/-- On the entire sharp case, membership for any real query time reduces to
two explicit strict inequalities. Both excluded endpoints are triple collisions. -/
theorem aligned_domain (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (H : MaximalFlight M X V D f) (ha : Aligned M X V) :
    D = Ioo (instant M X V - period M X V) (instant M X V) := by
  obtain ⟨C,u,h⟩ := fit hx he ha
  rw [h.domain hx ha H,h.period_eq]
  rfl

/-- For every ordinary negative-energy start, the forward interval is guaranteed.
At the upper endpoint a force and velocity test gives both implications. -/
theorem first_deadline (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (H : MaximalFlight M X V D f) :
    0 < instant M X V ∧ Ico 0 (instant M X V) ⊆ D ∧
    (instant M X V ∈ D ↔ ¬ Aligned M X V) ∧
    (Aligned M X V → D = Ioo (instant M X V - period M X V) (instant M X V)) := by
  refine ⟨instant_pos hx he,?_,survives_iff hx he H,aligned_domain hx he H⟩
  intro t ht
  apply reachable hx he H
  rw [abs_of_nonneg ht.1,deadline,oriented,ite_eq_left ht.1]
  exact ht.2

end RadialTime

end Horizon

end ThreeBody.Space
