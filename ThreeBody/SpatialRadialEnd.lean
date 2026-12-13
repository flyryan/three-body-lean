module

public import ThreeBody.SpatialRadialLaws

/-! # Exactly when the negative-energy deadline is a triple collision -/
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

theorem position_end (C : Sundman.Arc) (M : Masses) (X V : Triple3) (T : ℝ) :
    Tendsto (position C M X V T) (𝓝[<] T) (𝓝 (diag (M.center X + T • M.center V))) := by
  have hq := ((radius_end C T).div_const (√(M.spread X))).smul
    (tendsto_const_nhds (x := centered M X))
  have hc := ((line_deriv (M.center X) (M.center V) T).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := Iio T))
  rw [zero_div,zero_smul] at hq
  have hh := hq.add hc
  rw [zero_add] at hh
  exact hh

lemma cannot_reach (H : MaximalFlight M X V D f)
    (hl : Tendsto f (𝓝[<] T) (𝓝 (diag (M.center X + T • M.center V)))) :
    T ∉ D := by
  intro ht
  have h := H.flight.laws T ht
  have he := tendsto_nhds_unique (h.cont.tendsto.mono_left nhdsWithin_le_nhds) hl
  have hz := h.apart
  rw [he] at hz
  simp [Masses.spread,Masses.relative,diag] at hz

theorem FitsArc.whole (h : FitsArc M X V C u) (hx : Sundman.ordinary X)
    (ha : Aligned M X V) (H : MaximalFlight M X V D f) :
    span C (instant M X V) ⊆ D ∧
    EqOn f (position C M X V (instant M X V)) (span C (instant M X V)) := by
  rw [h.time]
  exact H.longest _ _ _ (h.flight hx ha) (h.initial ha).1 (h.initial ha).2

theorem aligned_end (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (H : MaximalFlight M X V D f) (ha : Aligned M X V) :
    Tendsto f (𝓝[<] (instant M X V)) (𝓝 (diag (M.center X + instant M X V • M.center V))) := by
  obtain ⟨C,u,h⟩ := fit hx he ha
  apply (position_end C M X V _).congr'
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self (instant M X V) C.period_pos)] with t ht
  exact ((h.whole hx ha H).2 ht).symm

/-- The full classification of equality at the forward radial deadline. -/
theorem attained_iff (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (H : MaximalFlight M X V D f) :
    instant M X V ∉ D ↔ Aligned M X V := by
  constructor
  · intro hn
    apply necessary hx he H
    intro S hs
    by_contra! ht
    exact hn (H.flight.interval.Icc_subset H.flight.origin hs ⟨(instant_pos hx he).le,ht.le⟩)
  exact fun ha => cannot_reach H (aligned_end hx he H ha)

theorem survives_iff (hx : Sundman.ordinary X) (he : M.energyOf X V < 0)
    (H : MaximalFlight M X V D f) :
    instant M X V ∈ D ↔ ¬ Aligned M X V := by
  rw [← attained_iff hx he H]
  exact not_not.symm

end RadialTime

end Horizon

end ThreeBody.Space
