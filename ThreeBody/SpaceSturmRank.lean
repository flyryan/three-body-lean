module

public import ThreeBody.SpaceSturmFurther

/-! # Selecting the order from the surviving roots -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

open ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Classify
open Residue
variable {p : Row} {x k r : ℝ} {z : Data p}

/-- The expensive feasibility tests for a nonzero velocity are run
only if at least one of the remaining roots has zero minor. -/
def swing (P : Panel p) (z : Data p) (w : Residue p) : Bool :=
  let Q := P.step ⟨.vanish,alignment z⟩
  decide (0<Q.size) && decide (0<(Q.sweep (further z w)).size)

def rank (P : Panel p) (z : Data p) : ℕ :=
  if 0<P.size then
    let w := still z
    if 0<(P.step ⟨.vanish,w⟩).size then 20
    else if swing P z w then 19
    else 18
  else 16

/-- The least sufficient order from the two rational parameters. -/
def level (k r : ℚ) : ℕ :=
  if 1<k then
    let p := base k r
    let z := data p k r
    rank ((Panel.start p).sweep (first z)) z
  else 16

variable {P : Panel p} {S : Finset ℝ}

lemma still_pass (h : P.Good S) (hz : ∀ x∈S, Fits z k r x) :
    0<(P.step ⟨.vanish,still z⟩).size ↔ ∃ x ∈ S, Locator.residual k r x=0 := by
  classical
  rw [(h.step_ok _).any]
  refine exists_congr fun x => ?_
  rw [Finset.mem_filter]
  refine and_congr_right fun hx => ?_
  change read x (still z)=0 ↔ _
  rw [(hz x hx).still_ok]

lemma swing_pass (h : P.Good S) (hz : ∀ x∈S, Fits z k r x) :
    swing P z (still z) = true ↔ ∃ x ∈ S, Locator.Mobile k r x := by
  classical
  have a := h.step_ok (⟨.vanish,alignment z⟩ : Gate p)
  dsimp only [swing]
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,a.any,a.pass]
  constructor
  · rintro ⟨_,x,hx,hg⟩
    obtain ⟨hx,hm⟩ := Finset.mem_filter.mp hx
    change read x (alignment z)=0 at hm
    rw [(hz x hx).alignment_ok] at hm
    obtain ⟨hu,hv⟩ := (hz x hx).further_ok.mp hg
    exact ⟨x,hx,hm,hu,hv⟩
  rintro ⟨x,hx,u⟩
  have he : x∈S.filter (Gate.holds (⟨.vanish,alignment z⟩ : Gate p)) := by
    refine Finset.mem_filter.mpr ⟨hx,?_⟩
    change read x (alignment z)=0
    rw [(hz x hx).alignment_ok,u.align]
  exact ⟨⟨x,he⟩,x,he,(hz x hx).further_ok.mpr ⟨u.positive,u.possible⟩⟩

end Classify

end ThreeBody.Space.RootSigns
