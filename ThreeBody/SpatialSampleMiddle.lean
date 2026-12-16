module

public import ThreeBody.SpatialSampleEqual

/-! # Two missing coefficients are forced by the shorter record for equal masses -/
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


namespace Sample
open Weighed Measurement
variable {X Y Z : Trial t} {r₀ : Prior} {m : ℕ}

open Many (empty)
variable {j : Data}

lemma middle (h : Pair empty i j) (hg : j.g=3*j.h) (hw : j.w=0)
    (hc : i.c12=j.c12) (hd : i.c13=j.c13) : i.c14=j.c14 ∧ i.c15=j.c15 := by
  have ha := sign_recovered h hg hw hc
  have hv : i.V=j.V := by
    have hh := h.sixth (Or.inl rfl)
    rw [ha,sub_self,mul_zero,add_zero] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h.bValid.size.ne')
  have hz : i.z^2=j.z^2 := by
    have he : i.c10=j.c10 := h.rows 10 empty.basic.2.2.1
    rw [Data.c10,Data.c10,h.common.cusp,ha,h.common.pull,second,second] at he
    apply mul_left_cancel₀ (mul_pos h.bValid.cusp h.bValid.single).ne'
    linear_combination 35/12*he
  have hy : i.z*i.y=j.z*j.y := by
    rw [Data.c13,Data.c13,h.common.cusp,h.common.radial,h.common.pull,hz] at hd
    apply mul_left_cancel₀ (mul_pos h.bValid.cusp h.bValid.single).ne'
    linear_combination 91/36*hd
  constructor
  · have h₄ : i.z^4=j.z^4 := by rw [show 4=2*2 by decide,pow_mul,hz,pow_mul]
    simp only [Data.c14,h.common.cusp,h.common.pull,h.common.skew,h.common.mix,ha,
      second,third,fourth,hw,hz,h₄,mul_zero,zero_mul]
  rw [Data.c15,Data.c15,h.common.size,h.common.radial,h.common.gravity,h.common.cusp,
    h.common.pull,h.common.skew,ha,hv,hz,hw]
  linear_combination (76*j.Λ*j.a*j.h/245)*hy

theorem equal (hm : Equal M) (t : ℝ) : Works M t 13 := by
  intro X Y hx hh hf hj
  obtain ⟨i,he,R,l,hi⟩ := hm.actual hx hh
  obtain ⟨j,hf',S,k,hj'⟩ := hm.actual (hf.1.trans hx) hf.2.1.1
  have hr (n : ℕ) (hn : n≤20) :
      Parameters.signal X n=Parameters.signal Y n ↔ i.coefficient n=j.coefficient n := by
    change Sweep.readings X.size t n=Sweep.readings Y.size t n ↔ _
    rw [he.reads,hf'.reads,he.possible.low hn,hf'.possible.low hn]
  have hp : Pair empty i j :=
    ⟨he.possible,hf'.possible,by simp [empty,Prior.holds],by simp [empty,Prior.holds],
      ⟨_,_,_,_,_,hi,hj'⟩, fun n hn => (hr n ((empty.higher hn).trans (by decide))).mp
        (hf.2.2 _ hn)⟩
  have hh' := (term_jet _ _ _ _ 13).mp hj
  obtain ⟨hg,hw⟩ := hm.constants hj'
  obtain ⟨h₁,h₂⟩ := middle hp hg hw ((hr 12 (by decide)).mp (hh' 12 (by decide)))
    ((hr 13 (by decide)).mp (hh' 13 le_rfl))
  have h₀ : Resolution.SixteenRange M := by
    apply Resolution.range_of_bounds <;> linarith only [hm.1,hm.2,M.h₁]
  apply works_of_order ((Resolution.sixteen_iff h₀).mpr le_rfl) t X Y hx hh hf
  apply (term_jet _ _ _ _ 16).mpr
  intro n hn
  by_cases hk : n≤13
  · exact hh' n hk
  apply (hr n (by omega)).mpr
  rcases (show n=14 ∨ n=15 ∨ n=16 by omega) with rfl|rfl|rfl
  · exact h₁
  · exact h₂
  exact hp.rows 16 (by simp [empty,Prior.rows])

end Sample
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
