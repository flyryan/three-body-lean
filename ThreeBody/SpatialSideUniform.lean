module

public import ThreeBody.SpatialSideExamples

/-! # The equal-row exception is precisely perpetual equilateral shape -/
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
variable {n : ℕ}

variable {p q : Shape} {x y : Row}

variable {N : Masses} {u v : Triple3 → E}

def smoothEdge (u : Triple3 → E) := ∀ y, AnalyticAt ℝ u y

lemma smooth_a : smoothEdge a := by
  intro y
  apply ContDiffAt.analyticAt
  unfold a
  fun_prop

lemma smooth_b : smoothEdge b := by
  intro y
  apply ContDiffAt.analyticAt
  unfold b
  fun_prop

lemma smooth_c : smoothEdge c := by
  intro y
  apply ContDiffAt.analyticAt
  unfold c
  fun_prop

lemma smoothEdge.squared (hu : smoothEdge u) (y : Triple3) :
    AnalyticAt ℝ (fun x => ‖u x‖^2) y := by
  simp only [←real_inner_self_eq_norm_sq]
  exact ContDiffAt.analyticAt ((hu y).contDiffAt.inner ℝ (hu y).contDiffAt)

lemma agree_near (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) (hu : smoothEdge u) (hv : smoothEdge v)
    (he : ∀ m, Same m (fun t => ‖u (f t)‖^2) (fun t => ‖v (g t)‖^2)) :
    EqOn (fun t => ‖u (f t)‖^2) (fun t => ‖v (g t)‖^2) (D ∩ F) := by
  have hf (s) (hs : s ∈ D ∩ F) := analytic_clock H ho hs.1 hu.squared
  have hg (s) (hs : s ∈ D ∩ F) := analytic_clock K hp hs.2 hv.squared
  have h₀ : (0:ℝ) ∈ D ∩ F := ⟨H.flight.origin,K.flight.origin⟩
  have hw := Signal.from_jet (hf 0 h₀) (hg 0 h₀) (all_smooth he)
    (all_smooth (fun n => (he n).symm)) (fun k => (he k).jets _ le_rfl)
  have hs := (H.flight.interval.ordConnected.inter K.flight.interval.ordConnected).isPreconnected
  exact fun t ht => (Signal.Branched.propagate hs hf hg h₀ hw t ht).self_of_nhds

theorem uniform_iff (H : MaximalFlight M P V D f) (ho : Sundman.ordinary P) :
    Uniform P V ↔ ∀ t ∈ D, Equilateral (f t) := by
  rw [←uniform_inputs H]
  have hf := dynamics H ho
  constructor
  · rintro ⟨ha,hb⟩ t ht
    have q := round hf ha hb
    exact ⟨agree_near H H ho ho smooth_a smooth_b (fun r => (q r).1.s) ⟨ht,ht⟩,
      agree_near H H ho ho smooth_b smooth_c (fun r => (q r).2.s) ⟨ht,ht⟩⟩
  intro he
  have h₁ : (observed f).a.s =ᶠ[𝓝 (0:ℝ)] (observed f).b.s :=
    eventually_of_mem (H.flight.isOpen.mem_nhds H.flight.origin) fun _ ht => (he _ ht).1
  have h₂ : (observed f).b.s =ᶠ[𝓝 (0:ℝ)] (observed f).c.s :=
    eventually_of_mem (H.flight.isOpen.mem_nhds H.flight.origin) fun _ ht => (he _ ht).2
  have h := (hf.regular 2).1.sizes
  exact (second_inside hf).mp ⟨h.a.congr .rfl h₁,h.b.congr .rfl h₂⟩

end ThreeBody.Space.Sides
