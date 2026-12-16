module

public import ThreeBody.SpatialSignalEquations
public import ThreeBody.SpatialSignalJets
public import ThreeBody.SpatialSignalOutcomes

/-! # Every ordinary derivative of the scalar record is a polynomial observable -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open scoped RealInnerProductSpace
variable {s u : ScalarFn} {v w : VectorFn}
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

open Tidal.LongRange (inertiaAt)
variable {D : Set ℝ}

lemma next_exists (a : ringOf) : ∃ b : ringOf, Rate a b := by
  obtain ⟨b,hb,hd⟩ := Poly.closed (show Poly a from a.property)
  exact ⟨⟨b,hb⟩,hd⟩

def jet : ℕ → ringOf
  | 0 => ⟨_,signal⟩
  | n+1 => (next_exists (jet n)).choose

lemma jet_step (n : ℕ) : Rate (jet n) (jet (n+1)) :=
  (next_exists (jet n)).choose_spec

lemma regular_near (h : Physical M e f t) (ho : Sundman.ordinary (f t)) :
    ∀ᶠ u in 𝓝 t, Sundman.ordinary (f u) := by
  obtain ⟨ha,hb,hc⟩ := (ordinary_edges _).mp ho
  filter_upwards [(h.cont.snd.fst.sub h.cont.fst).eventually_ne ha,
    (h.cont.snd.snd.sub h.cont.snd.fst).eventually_ne hb,
    (h.cont.fst.sub h.cont.snd.snd).eventually_ne hc] with u h₁ h₂ h₃
  exact (ordinary_edges _).mpr ⟨h₁,h₂,h₃⟩

theorem derivative_near (H : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (f t)) (n : ℕ) :
    iteratedDeriv n (inertiaAt M f) =ᶠ[𝓝 t] fun y => (jet n).val (sample M f y) := by
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    exact EventuallyEq.rfl
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine ih.deriv.trans ?_
    filter_upwards [H.isOpen.mem_nhds ht,regular_near (H.laws t ht) ho] with y hy hr
    exact (jet_step n (H.laws y hy) hr).deriv

theorem smooth_record (H : Flight M e D f) (ht : t ∈ D)
    (ho : Sundman.ordinary (f t)) : SmoothAt (inertiaAt M f) t := by
  intro n
  filter_upwards [H.isOpen.mem_nhds ht,regular_near (H.laws t ht) ho] with y hy hr
  exact ((jet_step n (H.laws y hy) hr).congr_of_eventuallyEq
    (derivative_near H hy hr n)).differentiableAt

end ThreeBody.Space.Signal
