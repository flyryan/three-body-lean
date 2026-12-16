module

public import ThreeBody.SpatialScaleReading

/-! # Distinguishing finite lists despite errors in time and size -/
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
open Sides
open scoped RealInnerProductSpace
namespace QuotientTest

variable {ι : Type*}

def Window (T : ι → Entry) (t ε : ℝ) : Prop :=
  ∀ i j, ¬(T i).same (T j) → 2*ε < |(T i).readAt t-(T j).readAt t|

lemma Entry.continuous (x : Entry) (ht : t ∈ x.domain) : ContinuousAt x.readAt t := by
  have h : Continuous (x.mass.spread (E:=E)) := by unfold Masses.spread Masses.relative; fun_prop
  exact h.continuousAt.comp (x.maximal.flight.laws _ ht).cont

lemma room [Finite ι] (T : ι → Entry)
    (he : ∀ i j, (T i).readAt t=(T j).readAt t → (T i).same (T j)) :
    ∃ ε : ℚ, 0 < ε ∧ Window T t ε := by
  have hw : ∀ᶠ r in 𝓝 (0:ℝ), Window T t r := by
    unfold Window
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hh : (T i).same (T j)
    · exact Eventually.of_forall fun _ hn => False.elim (hn hh)
    have hp := abs_pos.mpr (sub_ne_zero.mpr (mt (he i j) hh))
    have hl : ContinuousAt (fun u : ℝ => 2*u) 0 := by fun_prop
    exact (hl.eventually (gt_mem_nhds (by simpa using hp))).mono fun _ h _ => h
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hw
  obtain ⟨ε,hε,hε'⟩ := exists_rat_btwn hr
  exact ⟨ε,by exact_mod_cast hε,hb (by rw [Real.dist_eq,sub_zero,abs_of_pos hε];exact hε')⟩

/-- Two candidate entries may be sampled at independent times inside
the same clock window. Each reading may have its own error. -/
def Reliable (T : ι → Entry) (q δ ε : ℝ) : Prop :=
  ∀ i j u v z, |u-q| < δ → |v-q| < δ →
    |(T i).readAt u-z| ≤ ε → |(T j).readAt v-z| ≤ ε → (T i).same (T j)

lemma margin [Finite ι] (T : ι → Entry) (ht : ∀ i, t ∈ (T i).domain)
    (he : Window T t a) :
    ∃ δ : ℚ, 0 < δ ∧ Reliable T t δ a := by
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,t), ∀ i j, ¬(T i).same (T j) →
      2*a < |(T i).readAt p.1-(T j).readAt p.2| := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : (T i).same (T j)
    · exact Eventually.of_forall fun _ hn => False.elim (hn h)
    have hc : ContinuousAt (fun p : ℝ × ℝ =>
        |(T i).readAt p.1-(T j).readAt p.2|) (t,t) :=
      (((T i).continuous (ht i) |>.comp continuousAt_fst).sub
        ((T j).continuous (ht j) |>.comp continuousAt_snd)).abs
    exact (hc.eventually (lt_mem_nhds (he i j h))).mono fun _ hu _ => hu
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hh
  obtain ⟨δ,hδ,hδ'⟩ := exists_rat_btwn hr
  refine ⟨δ,by exact_mod_cast hδ,?_⟩
  intro i j u v z hu hv hz hw
  by_contra hn
  have h : dist (u,v) (t,t) < r := by
    simpa [Prod.dist_eq,Real.dist_eq] using And.intro (hu.trans hδ') (hv.trans hδ')
  have hx := hb h i j hn
  exact hx.not_ge ((abs_sub_le _ z _).trans (by rw [abs_sub_comm z];linarith))

end QuotientTest

end ThreeBody.Space.Tidal.LongRange.Impact
