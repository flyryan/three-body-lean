module

public import ThreeBody.SpatialSymmetryQueriesRestart

/-! # A common isolation window for all positive amplitudes of one record -/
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


namespace SymmetryQueries
open OddTest
variable {j : Data} {X : Trial t} {m : ℕ} {l : ℝ}

open scoped NNReal
open Lift.Window (Bounded)
variable {ρ : ℝ≥0} {H : ℝ}

lemma bound (hi : Possible i) (hv : i.p^2 < i.V) :
    ∃ ρ : ℝ≥0, 0<ρ ∧ ∃ H, Bounded (record i) ρ H := by
  obtain ⟨t,X,_,he⟩ := possible hi hv (one_pos : (0:ℝ)<1)
  obtain ⟨d₀,k₀,h⟩ := Window.bounded (analytic_chart X.valid (regular_launch X.valid) X.inside)
  exact ⟨_,Window.shrink_pos d₀,k₀,by rw [←he];exact h⟩

lemma resize (hb : 0<b) (hi : Bounded (record i) ρ H) :
    Bounded (record (amplify b i)) ρ (b*H) := by
  intro n
  rw [readings,norm_mul,Real.norm_of_nonneg hb.le,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hi n) hb.le

lemma earlier (hx : At G X) (hb : Bounded (Parameters.signal X) ρ H)
    (hs : 0<s) (h₁ : s<(ρ:ℝ)^3) :
    ∃ Y : Trial s, At G Y ∧ Parameters.signal Y=Parameters.signal X := by
  apply rebase hx hs
  rintro u ⟨ha,hc⟩
  exact Window.isolation X.valid X.inside hb
    (by rw [hx.1.2.1];exact mem_univ _) hc.ne (by rw [abs_of_neg (by linarith)];linarith)

def rescaled (A l : ℝ) (J : Coeff) : Coeff := fun n => A*l^n*J n

theorem stretch (hi : Possible i) (hv : i.p^2 < i.V) (hg : 0<G) (hs : 0<s) :
    ∀ᶠ l in 𝓝[>] (0:ℝ), ∀ A : ℝ, 0<A →
      ∃ X : Trial s, At G X ∧ Parameters.signal X=rescaled A l (record i) := by
  obtain ⟨ρ,hr,H,hb⟩ := bound hi hv
  have ht : Tendsto (fun l : ℝ => l^3*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_id.pow 3).mul_const s).tendsto.mono_left
      (nhdsWithin_le_nhds (a:=(0:ℝ)) (s:=Ioi 0))
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds
    (show (0:ℝ)<(ρ:ℝ)^3 by positivity))] with l hl hw A ha
  change 0<l at hl
  have hx : 0<A*l^4 := by positivity
  obtain ⟨t,X,h,he⟩ := possible (allowed hi hx) hv hg
  obtain ⟨Y,hy,he'⟩ := earlier h (by rw [he];exact resize hx hb :
    Bounded (Parameters.signal X) ρ (A*l^4*H)) (by positivity : 0<l^3*s) hw
  obtain ⟨Z,hz,hp⟩ := adjust hl hs rfl hy
  refine ⟨Z,hz,?_⟩
  funext n
  rw [hp,he',he,Similarity.change,Similarity.weight,rescaled,readings]
  field_simp

end SymmetryQueries
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
