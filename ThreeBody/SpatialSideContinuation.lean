module

public import ThreeBody.SpatialSideObservable

/-! # Agreement of every ordinary derivative determines the complete distance histories -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Sides

open scoped RealInnerProductSpace
open ThreeBody.Release
variable {M : Masses} {P V : Triple3} {D : Set ℝ} {f g : ℝ → Triple3}
  {T i j k t : ℝ} {X Y Z : Edge}
open Signal (Branched analytic_series translated)
variable {F : Set ℝ} {Q W : Triple3} {h : Triple3 → ℝ} {w : ℕ → Sphere}

def distances (P : Triple3) := (‖P.2.1-P.1‖,‖P.2.2-P.2.1‖,‖P.1-P.2.2‖)

lemma all_smooth {r s : Trace} (h : ∀ n : ℕ, Same n r s) : Signal.SmoothAt r 0 :=
  fun i => (h (i+1)).left i (Nat.lt_succ_self _)

theorem continuous_reading (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (ha : ∀ y, AnalyticAt ℝ h y)
    (he : ∀ n, Same n (fun t => h (f t)) (fun t => h (g t))) :
    EqOn (fun t => h (f t)) (fun t => h (g t)) (D ∩ F) := by
  have hf := analytic_clock H ho H.flight.origin ha
  have hg := analytic_clock K hp K.flight.origin ha
  have h₀ := Signal.from_jet hf hg (all_smooth he)
    (all_smooth (fun n => (he n).symm)) (fun k => (he k).jets _ le_rfl)
  have hs := (H.flight.interval.ordConnected.inter K.flight.interval.ordConnected).isPreconnected
  exact fun _ ht => (Signal.Branched.propagate hs (fun _ hu => analytic_clock H ho hu.1 ha)
    (fun _ hu => analytic_clock K hp hu.2 ha) ⟨H.flight.origin,K.flight.origin⟩ h₀ _ ht).self_of_nhds

attribute [local fun_prop] ContDiffAt.inner

lemma lift_length (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (u : Triple3 → E) (ha : ∀ y, AnalyticAt ℝ u y)
    (he : ∀ n, Same n (fun t => ‖u (f t)‖^2) (fun t => ‖u (g t)‖^2)) :
    EqOn (fun t => ‖u (f t)‖) (fun t => ‖u (g t)‖) (D ∩ F) := by
  have hh (y) : AnalyticAt ℝ (fun x => ‖u x‖^2) y := by
    simp only [←real_inner_self_eq_norm_sq]
    exact ContDiffAt.analyticAt ((ha y).contDiffAt.inner ℝ (ha y).contDiffAt)
  have hs := continuous_reading H K ho hp hh he
  intro t ht
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt (hs ht)

theorem complete_distances (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (he : ∀ n, Three n (observed f) (observed g)) :
    EqOn (fun t => distances (f t)) (fun t => distances (g t)) (D ∩ F) := by
  have hh := lift_length H K ho hp
  have h₁ := hh a (by intro y;apply ContDiffAt.analyticAt;unfold a;fun_prop)
    (fun n => (he n).a)
  have h₂ := hh b (by intro y;apply ContDiffAt.analyticAt;unfold b;fun_prop)
    (fun n => (he n).b)
  have h₃ := hh c (by intro y;apply ContDiffAt.analyticAt;unfold c;fun_prop)
    (fun n => (he n).c)
  exact fun _ ht => Prod.ext (h₁ ht) (Prod.ext (h₂ ht) (h₃ ht))

end ThreeBody.Space.Sides
