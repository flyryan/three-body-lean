module

public import ThreeBody.SpatialWindowIdentify
public import ThreeBody.SpaceFlyoutCoulombImpactProgBoxClusterTrioExact

/-! # The exact error tolerance for the two triples of motions -/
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

open Program.ProofBox (reached)
open Program.ProofBox.Cluster
open Program.ProofBox.Cluster.Trio
variable {keep : Bool} {u v w : Event t}

/-- The three predictions in increasing order near the collision. -/
def predictions (u v w : Event t) : Fin 3 → ℝ → ℝ :=
  ![v.size,u.size,w.size]

def Symmetric (u : Event t) := ∀ n, n%2=1 → u.row n=0

lemma three_end (hu : Symmetric u) (hv : Symmetric v) (hw : Symmetric w) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ ε : ℝ, Enough (Dates t δ) {t+δ}
      (fun _ => ε) (predictions u v w) := by
  have ha (y : Event t) : AnalyticAt ℝ (chart y.size t) 0 :=
    analytic_chart y.hit.maximal y.hit.ordinary (mem_univ t)
  have h1 (i : Fin 3) : predictions u v w i t=1 := by
    fin_cases i
    · exact v.hit.size
    · exact u.hit.size
    exact w.hit.size
  apply forward _ (fun i j => (h1 i).trans (h1 j).symm)
  · intro i
    fin_cases i
    · exact hv
    · exact hu
    exact hw
  intro i
  fin_cases i
  · exact ha v
  · exact ha u
  exact ha w

lemma smallest (h : Record keep G u v w) :
    ∀ᶠ s in 𝓝[≠] t, w.size s-u.size s < u.size s-v.size s := by
  have hs : w.row 18-u.row 18 < u.row 18-v.row 18 := by
    have h1 := h.gapAB
    have h2 := h.gapAC
    cases keep <;> norm_num [reached] at h1 h2 <;> linarith only [h1,h2]
  have hw : Jet 17 w.size t u.size t := by
    rw [term_jet]
    exact fun i hi => ((term_jet _ _ _ _ _).mp h.second i hi).symm
  filter_upwards [tendsto_order.1 ((Event.limit18 h.first).sub (Event.limit18 hw)) |>.1
    0 (sub_pos.mpr hs),self_mem_nhdsWithin] with s hpos hne
  rw [←sub_div] at hpos
  have hp : 0 < (s-t)^6 :=
    Even.pow_pos (by decide : Even 6) (sub_ne_zero.mpr (show s≠t from hne))
  exact sub_pos.mp (by simpa only [zero_mul] using (lt_div_iff₀ hp).mp hpos)

/-- At a fixed sufficiently short window, the nearest pair gives a
strict cutoff for identifying all three candidates. -/
theorem precision (h : Record keep G u v w) (hu : Symmetric u)
    (hv : Symmetric v) (hw : Symmetric w) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ ε : ℝ,
      Enough (Dates t δ) {t+δ} (fun _ => ε) (predictions u v w) ∧
      (Identify (Dates t δ) (fun _ => ε) (predictions u v w) ↔
        2*ε < w.size (t+δ)-u.size (t+δ)) := by
  have ht : Tendsto (fun δ => t+δ) (𝓝[>] (0:ℝ)) (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,add_zero] using
        (tendsto_const_nhds (x:=t)).add (tendsto_id.mono_left
          (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0)))
    filter_upwards [self_mem_nhdsWithin] with δ hd
    exact (lt_add_of_pos_right t (show 0<δ from hd)).ne'
  filter_upwards [ht.eventually h.strictly_ordered,ht.eventually (smallest h),three_end hu hv hw]
    with δ ⟨h1,h2⟩ hmin he
  intro ε
  refine ⟨he ε,?_⟩
  unfold Identify
  rw [(he ε).same_tasks,←Identify,single_iff]
  constructor
  · intro h0
    simpa [predictions,abs_of_pos (sub_pos.mpr h2)] using h0 2 1 (by decide)
  intro h0 i j hij
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals
    norm_num [predictions]
    rw [lt_abs]
    first | left; linarith | right; linarith

end Measurement
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
