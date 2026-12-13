module

public import ThreeBody.FallFocus

/-! # The comparison for labeled distances and arbitrary positive masses -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Euler (Path)
open ThreeBody.Uniform
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {T S t r : ℝ} {q v p w : ℝ → Bodies E} {M : Masses} {F : Gaps} {Q V : Bodies E}

variable {h d a b c k g : ℝ}

namespace Edge
open Metric Topology
variable {ι : Type*} {L : Filter ι} {s u : Triple} {X : Domain E M h}

variable [ProperSpace E] {A : Axes E}

open Hill

/-- Two triples of distances realized by the same limiting sequence
of ordinary releases, with three distinct bodies at the arrival. -/
def FocusPair (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Masses) (h : ℝ) (s u : Triple) :=
  Hill.positive u ∧ ∃ (Q : Bodies E) (T : ℝ),
    distances Q = s ∧ Nonempty (Approach M h Q T u (atTop : Filter ℕ))

theorem focus_pair (hh : 0 < h) (x : graph A M h) (hp : Hill.positive (finish x)) :
    FocusPair E M h (source x) (finish x) :=
  ⟨hp,A.render (source x),duration x,realized_limit hh x.property⟩

namespace FocusPair
open Relabel
variable {b c : Triple}

omit [ProperSpace E] in
lemma rotate (H : FocusPair E M h s u) :
    FocusPair E (Relabel.next M) h (cycle s) (cycle u) := by
  obtain ⟨hu,Q,T,rfl,⟨D⟩⟩ := H
  refine ⟨⟨hu.2.1,hu.2.2,hu.1⟩,cycle Q,T,Binary.cycle_distances Q,⟨?_⟩⟩
  refine ⟨D.hh,D.time,fun n t => cycle (D.q n t),fun n t => cycle (D.v n t),
    fun i => Binary.cycle_contact (D.motion i),
    fun i => (Binary.cycle_binding M _).trans (D.level i),?_,D.stop,?_⟩
  · exact D.start.snd_nhds.fst_nhds.prodMk_nhds
      (D.start.snd_nhds.snd_nhds.prodMk_nhds D.start.fst_nhds)
  simp only [Binary.cycle_distances]
  exact D.arrival.snd_nhds.fst_nhds.prodMk_nhds
    (D.arrival.snd_nhds.snd_nhds.prodMk_nhds D.arrival.fst_nhds)

theorem directed (A : Axes E) (H : FocusPair E M h s u) (hf : M.Represents F)
    (hs : between .two s) :
    ∃ (T : ℝ) (z : ℝ → State E) (R : ℝ → Form) (e : E),
      Flat.Directed M h T F z R e ∧ distances (z 0).1 = s ∧ distances (z T).1 = u := by
  obtain ⟨hu,Q,T,hx,⟨D⟩⟩ := H
  obtain ⟨z,R,K,h₁,h₂⟩ := D.marked A hf hu
  have hi := (congrArg distances h₁).trans hx
  obtain ⟨e,he⟩ := Flat.direct K (hi.symm ▸ hs)
  exact ⟨T,z,R,e,he,hi,h₂⟩

theorem compare_two (A : Axes E) (H : FocusPair E M h s u) (G : FocusPair E M h b c)
    (hs : between .two s) (hb : between .two b) :
    (s.1 / s.2.2 < b.1 / b.2.2 → u.1 / u.2.2 < c.1 / c.2.2) ∧
    (u.1 / u.2.2 = c.1 / c.2.2 → s = b) := by
  obtain ⟨F,hf⟩ := M.exists_euler
  obtain ⟨T,z,R,e,D,rfl,rfl⟩ := H.directed A hf hs
  obtain ⟨S,w,B,f,K,rfl,rfl⟩ := G.directed A hf hb
  rw [D.read D.before,K.read K.before,D.read D.last,K.read K.last]
  exact ⟨D.ordered K,D.recover K⟩

end FocusPair

end Edge

end ThreeBody.Release
