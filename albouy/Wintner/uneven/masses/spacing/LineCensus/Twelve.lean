module

public import LineCensus.Mirror
public import LinePack.Sort

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

open Beam
abbrev Order := Equiv.Perm Four.Label
abbrev MetricTable := Four.Label→Four.Label→ℝ

def forward (π : Order) := π 0<π 3

def orders : Finset Order := Finset.univ.filter forward

def rev (π : Order) : Order := EqualStep.flip.trans π

theorem rev_rev (π : Order) : rev (rev π)=π := by
  apply Equiv.ext
  intro i
  simp [rev,EqualStep.flip]

theorem rev_iff (π : Order) : forward (rev π) ↔ ¬forward π := by
  change π 3<π 0 ↔ ¬π 0<π 3
  rw [not_lt]
  exact ⟨fun a=>a.le,fun a=>a.lt_of_ne (π.injective.ne (by decide))⟩

theorem twelve : orders.card=12 := by
  have r := Finset.card_filter_add_card_filter_not (s:=Finset.univ) forward
  have e : orders.card=(Finset.univ.filter (fun π=>¬forward π)).card := by
    apply Finset.card_bij (fun π _=>rev π)
    · exact fun π h=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun k=>(rev_iff _).mp k (Finset.mem_filter.mp h).2⟩
    · exact fun _ _ _ _ h=>by simpa only [rev_rev] using congrArg rev h
    intro π h
    exact ⟨rev π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (rev_iff _).mpr (Finset.mem_filter.mp h).2⟩,rev_rev _⟩
  have a : (Finset.univ : Finset Order).card=24 := by
    rw [Finset.card_univ,Fintype.card_perm,Fintype.card_fin];rfl
  rw [a,←e] at r
  change orders.card+orders.card=24 at r
  omega

variable {X : Four.Label→ℝ} {u : Row Four.Label ℝ} {x : V ℝ}

lemma forward_sort (s : Function.Injective X) :
    ∃ π∈orders, StrictMono (X ∘ π) ∨ StrictMono (fun i=> -X (π i)) := by
  obtain ⟨π,b⟩:=LinePack.arrange X s
  by_cases f : forward π
  · exact ⟨π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,f⟩,.inl b⟩
  refine ⟨rev π,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(rev_iff _).mpr f⟩,.inr ?_⟩
  intro i j h
  exact neg_lt_neg (b (Fin.rev_lt_rev.mpr h))

def distances (u : Row Four.Label ℝ) : MetricTable :=
  fun i j=>len (u i-u j)/len (u 0-u 1)

def lengths (X : Four.Label→ℝ) : MetricTable :=
  fun i j=>|X i-X j|/|X 0-X 1|

lemma chart (l : Line x u) (e : x ⬝ᵥ x=1) : distances u=lengths (angle u x) := by
  funext i j
  simp only [distances,lengths,span l e]

lemma reflect_lengths (X : Four.Label→ℝ) :
    lengths (fun i=> -X i)=lengths X := by
  funext i j
  simp only [lengths,neg_sub_neg,abs_sub_comm (X j) (X i),abs_sub_comm (X 1) (X 0)]

end LineCensus
