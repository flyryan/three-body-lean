module

public import ThreeBody.SpatialRadialPath

/-! # A homothetic flight in the original coordinates -/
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

/-- Every interior point obeys the physical equations with the given energy.
Collisions of only two bodies cannot occur on this arc. -/
theorem laws (h : FitsArc M X V C u) (hx : Sundman.ordinary X)
    (ha : Aligned M X V) (ht : t ∈ span C T) :
    Physical M C.e (position C M X V T) t := by
  have ho := position_ordinary (M := M) hx V ht
  have hd := position_rate M X V ht
  have hg : deriv (position C M X V T) =ᶠ[𝓝 t] velocityAt C M X V T := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (position_rate M X V hs).deriv
  have hw := (ordinary_edges _).mp ho
  refine ⟨Sundman.size_pos _ ho,hd.continuousAt,(M.center_deriv hd).differentiableAt,?_,?_,?_,?_⟩
  · intro _
    rw [hd.deriv]
    exact ⟨energy_eq h hx ht,hd.differentiableAt,(velocity_rate h hx ha ht).congr_of_eventuallyEq hg⟩
  · exact fun he => (hw.1 (sub_eq_zero.mpr he.symm)).elim
  · exact fun he => (hw.2.1 (sub_eq_zero.mpr he.symm)).elim
  exact fun he => (hw.2.2 (sub_eq_zero.mpr he.symm)).elim

lemma FitsArc.start_span (h : FitsArc M X V C u) : 0 ∈ span C (C.elapsed u) := by
  have ht : C.elapsed u < C.period :=
    C.elapsed_strict (Ioo_subset_Icc_self h.interior) (right_mem_Icc.mpr (by positivity))
      h.interior.2
  exact ⟨sub_neg.mpr ht,C.elapsed_pos h.interior.1⟩

theorem FitsArc.flight (h : FitsArc M X V C u) (hx : Sundman.ordinary X)
    (ha : Aligned M X V) :
    Flight M C.e (span C (C.elapsed u)) (position C M X V (C.elapsed u)) :=
  ⟨isOpen_Ioo,isPreconnected_Ioo,h.start_span,fun _ ht => laws h hx ha ht⟩

theorem FitsArc.initial (h : FitsArc M X V C u) (ha : Aligned M X V) :
    position C M X V (C.elapsed u) 0 = X ∧
    HasDerivAt (position C M X V (C.elapsed u)) V 0 := by
  have hp : 0 < √(M.spread X) := h.radius ▸ C.radius_pos h.interior
  have hv := phase_at C (Ioo_subset_Icc_self h.interior)
  constructor
  · rw [position,radiusAt,sub_zero,hv,h.radius,div_self hp.ne',one_smul,
      zero_smul,add_zero,restore]
  have he : velocityAt C M X V (C.elapsed u) 0 = V := by
    rw [velocityAt,speedAt,sub_zero,hv,h.velocity,neg_neg,div_div,
      ← pow_two,Real.sq_sqrt (Real.sqrt_pos.mp hp).le,← ha.1,restore]
  simpa only [he] using position_rate M X V h.start_span

end RadialTime

end Horizon

end ThreeBody.Space
