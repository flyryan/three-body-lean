module

public import Tilt.Pull
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Embedding a genuine time interval in the field, with the correct derivatives. -/
@[expose] public section
noncomputable section
namespace Tilt
open Filter Set Topology
open scoped Matrix ContDiff

variable {C : Clock} {M : System} {I : Set ℝ} {q v : ℝ → Q ℝ}
  {x y : Q C.FieldAt}

namespace Clock

theorem Triple.of_smooth (h : ∀ᶠ t in C.atU, ContDiffAt ℝ ∞ q t) :
    ∃ x, C.Triple q x := by
  have g (i j) : C.Good (fun t => q t i j) :=
    h.mono fun _ c => contDiffAt_pi.mp (contDiffAt_pi.mp c i) j
  exact ⟨fun i j => C.val _ (g i j), fun _ _ => rfl⟩

theorem Triple.diff (a : C.Triple q x) (b : C.Triple v y)
    (h : ∀ᶠ t in C.atU, ContDiffAt ℝ ∞ q t)
    (d : ∀ᶠ t in C.atU, HasDerivAt q (v t) t) :
    ∀ i, diffV C.tick (x i) = y i := by
  intro i
  ext j
  have g : C.Good (fun t => q t i j) :=
    h.mono fun _ c => contDiffAt_pi.mp (contDiffAt_pi.mp c i) j
  have r : C.val _ g = x i j := Subtype.ext (a i j)
  have u : ∀ᶠ t in C.atU, HasDerivAt (fun s => q s i j) (v t i j) t :=
    d.mono fun _ c => hasDerivAt_pi.mp (hasDerivAt_pi.mp c i) j
  rw [diffV_apply,← r]
  exact (C.tick_val g u).trans (b i j)

end Clock

theorem Physical.track (p : Physical M I q v) (t : C.instant ∈ I) :
    ∃ x y, C.Triple q x ∧ C.Triple v y ∧
      Track C.tick M (M.centered x) (M.centered y) := by
  have h : ∀ᶠ t in C.atU, t ∈ I := C.near (p.open_time.mem_nhds t)
  have cq := h.mono fun _ w => (p.smooth w).1
  have cv := h.mono fun _ w => (p.smooth w).2
  obtain ⟨x,a⟩ := Clock.Triple.of_smooth cq
  obtain ⟨y,b⟩ := Clock.Triple.of_smooth cv
  exact ⟨x,y,a,b,Track.normalize C.constants (a.apart (p.apart _ t) (p.first _ t).continuousAt)
    (a.diff b cq (h.mono p.first)) (b.diff (a.force M) cv (h.mono p.second))⟩

end Tilt
