module

public import ExitTest.Normal
public import Outbound.Separate

@[expose] public section
noncomputable section
namespace ExitTest
open Tilt Four Horizon Name Polynomial Set Filter Topology
open scoped Matrix
variable {ι : Type} [Fintype ι] {m : ι→ℝ} {q v : ℝ → Row ι ℝ} {u b : Row ι ℝ} {I : Set ℝ}

open Beam

def checklist (ι : Type) [Fintype ι] (r : Route (action ι) (invTime ι) (test ι)) :
    List (Algebraic ι) := (List.range (r.top+1)).map r.member

def Passes (L : List (Algebraic ι)) (m : ι→ℝ) (u b : Row ι ℝ) : Prop :=
  ∀ p ∈ L, agrees p m u b

lemma in_list {r : Route (action ι) (invTime ι) (test ι)} :
    Passes (checklist ι r) m u b ↔ ∀ i ≤ r.top, agrees (r.member i) m u b := by
  simp [Passes,checklist]

variable (r : Route (action ι) (invTime ι) (test ι))
include r

lemma whole_tail (s : Separate m I q v u) (d : Gives m q u b) :
    (∀ᶠ t in atTop,leanOn (q t)) ↔ Passes (checklist ι r) m u b := by
  rw [in_list,←decide_tail s d r]
  exact eventually_congr ((eventually_gt_atTop (0:ℝ)).mono fun _ a => (flat_eval m q v u a).symm)

def Realized (m : ι → ℝ) (u b : Row ι ℝ) :=
  ∃ (T : ℝ) (q v : ℝ → Row ι ℝ), Separate m (Ioi T) q v u ∧ Gives m q u b ∧
    (∀ t∈Ioi T,leanOn (q t)) ∧ ¬Plane (Ioi T) q

theorem realize (o : ι) (p : ∀ i,0<m i) (a : Apart u) :
    Realized m u b ↔ Passes (checklist ι r) m u b ∧ ¬Common u b := by
  constructor
  · rintro ⟨T,q,v,s,h,x,y⟩
    exact ⟨(whole_tail r s h).mp (s.late.mono x),mt (fixed_iff o s h).mpr y⟩
  · rintro ⟨h,w⟩
    obtain ⟨T,q,v,s,d⟩:=Outbound.prescribe p a b
    obtain ⟨k,g⟩:=eventually_atTop.mp (s.late.and ((whole_tail r s d).mpr h))
    have e : Separate m (Ioi k) q v u :=
      ⟨⟨p,isOpen_Ioi,isPreconnected_Ioi,fun t l => s.run.apart t (g t l.le).1,
        fun t l => s.run.first t (g t l.le).1,fun t l => s.run.second t (g t l.le).1⟩,
       eventually_gt_atTop k,a,s.limit⟩
    exact ⟨k,q,v,e,d,fun t l => (g t l.le).2,mt (fixed_iff o e d).mp w⟩

omit r in
theorem finite (o : ι) : ∃ L : List (Algebraic ι),
    (∀ (m : ι → ℝ) (u b : Row ι ℝ) (I : Set ℝ) (q v : ℝ → Row ι ℝ),
      Separate m I q v u → Gives m q u b →
      ((∀ᶠ t in atTop, leanOn (q t)) ↔ Passes L m u b)) ∧
    (∀ (m : ι → ℝ) (u b : Row ι ℝ), (∀ i,0<m i) → Apart u →
      (Realized m u b ↔ Passes L m u b ∧ ¬Common u b)) := by
  obtain ⟨r⟩:=stops (test ι)
  exact ⟨checklist ι r,fun _ _ _ _ _ _ => whole_tail r,fun _ _ _ => realize r o⟩

#print axioms ExitTest.finite

end ExitTest
