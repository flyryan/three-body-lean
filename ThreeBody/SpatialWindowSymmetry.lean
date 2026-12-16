module

public import ThreeBody.SpatialWindowChoice

/-! # One endpoint for symmetric size predictions -/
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


namespace Measurement

variable {ι : Type*} {signal : ι → ℝ → ℝ}

lemma reflect (ha : AnalyticAt ℝ (chart p t) 0)
    (ho : ∀ n, n%2=1 → term (chart p t) n=0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), p (t+δ)=p (t-δ) := by
  let q := chart p t
  have hv : AnalyticAt ℝ (fun u => q (-u)) 0 :=
    (show AnalyticAt ℝ q (-(0:ℝ)) from by simpa using ha).comp
      (analyticAt_id.neg)
  have hw : q =ᶠ[𝓝 0] fun u => q (-u) := by
    apply near_zero ha hv
    intro i
    rw [iteratedDeriv_comp_neg,neg_zero,smul_eq_mul]
    rcases Nat.even_or_odd i with h|h
    · rw [h.neg_one_pow,one_mul]
    have ht : iteratedDeriv i q 0=0 :=
      (div_eq_zero_iff.mp (ho i (Nat.odd_iff.mp h))).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
    rw [ht,mul_zero]
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp hw
  filter_upwards [Ioo_mem_nhdsGT (pow_pos (show 0<r from hr) 3)] with δ hδ
  obtain ⟨d,hd,h₀⟩ := positive_cube hδ.1
  have h₁ : d<r := (show Odd 3 by decide).strictMono_pow.lt_iff_lt.mp (h₀.trans_lt hδ.2)
  have he : d ∈ Metric.ball (0:ℝ) r := by simpa [Real.dist_eq,abs_of_pos hd] using h₁
  have heq : q d=q (-d) := hg he
  simpa only [q,chart,h₀,Odd.neg_pow (show Odd 3 by decide),sub_eq_add_neg] using heq

/-- Symmetric predictions with a common central value need just the
right endpoint, regardless of the noise level. -/
theorem forward [Finite ι] (ha : ∀ i, AnalyticAt ℝ (chart (signal i) t) 0)
    (he : ∀ i j, signal i t=signal j t)
    (ho : ∀ i n, n%2=1 → term (chart (signal i) t) n=0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ ε : ℝ,
      Enough (Dates t δ) {t+δ} (fun _ => ε) signal := by
  have hall : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ i, signal i (t+δ)=signal i (t-δ) :=
    eventually_all.mpr (fun i => reflect (ha i) (ho i))
  filter_upwards [preserve ha,hall,self_mem_nhdsWithin] with δ hw hr hd
  intro ε
  refine ⟨singleton_subset_iff.mpr (ends_subset (le_of_lt hd) (Or.inl rfl)),?_⟩
  intro i j h
  refine (hw ε).2 i j ?_
  have hx := h _ (mem_singleton (t+δ))
  rintro _ (rfl|rfl|⟨_,h⟩)
  · exact hx
  · rw [←hr,←hr]; exact hx
  exact (h he).elim

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
