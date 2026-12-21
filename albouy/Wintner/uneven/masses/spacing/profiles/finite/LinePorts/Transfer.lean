module

public import LinePorts.Distance

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


namespace Record
variable {F : Frame} {m : Col} {r w : ℝ}
  {J : Label→Label→PS} {P L N : Jet}

theorem seeds (h : Record F m r w J P L N) :
    Start (F.run J P L N) 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,h.initial⟩
  · simpa [Frame.run,Frame.resolve] using Frame.seed h.first F.cx
  · simpa [Frame.run,Frame.resolve] using Frame.seed h.first F.cy
  · simpa [Frame.run,Frame.resolve] using Frame.seed h.first F.cz
  · simpa [Frame.run,Frame.resolve] using Frame.seed h.second F.cx
  · simpa [Frame.run,Frame.resolve] using Frame.seed h.second F.cy
  · simpa [Frame.run,Frame.resolve] using Frame.seed h.second F.cz
  · simpa [Frame.run,Frame.resolve] using Frame.seed h.third F.cx
  · simpa [Frame.run,Frame.resolve] using Frame.seed h.third F.cy
  · simpa [Frame.run,Frame.resolve] using Frame.seed h.third F.cz

theorem dynamics (h : Record F m r w J P L N) :
    Base (F.table m) (F.run J P L N) r w :=
  ⟨h.seeds,h.rule,F.drive h.first,F.drive h.second,F.drive h.third⟩

end Record

def firstEdge : Edge := ⟨(0,1),by decide⟩

open LinePairs

theorem list (F : Frame) (m : Col) (h : Chart F m) (s : Admissible (F.params m)) :
    ∃ b : Finset (ℝ × ℝ),b.card ≤ 18 ∧ ∀ r w, r≠0 → ∀ J P L N,
    Record F m r w J P L N → (r,w) ∈ b := by
  obtain ⟨b,c,t⟩:=scales firstEdge h.data s
  exact ⟨b,c,fun r w n J _ _ _ a=>t r w n _ a.dynamics (F.planar a.plane J)⟩

#print axioms Record.dynamics
#print axioms list

end

end LinePorts
