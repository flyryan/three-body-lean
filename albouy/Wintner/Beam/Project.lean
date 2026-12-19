module

public import Beam.Rigidity

@[expose] public section
noncomputable section
namespace Beam
open Set Filter Topology Polynomial

open Four Tilt Horizon
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Chords Finset
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}

def cast (X Y : ι → ℝ) (t : ℝ) (i : ι) := X i + t*Y i

omit [Fintype ι] in
lemma late_sign (h : Chords.Unique X Y) (a : i≠j) : ∀ᶠ t in atTop,
    (0<cast X Y t i-cast X Y t j ∧ 0<cast X Y (t+1) i-cast X Y (t+1) j) ∨
    (cast X Y t i-cast X Y t j<0 ∧ cast X Y (t+1) i-cast X Y (t+1) j<0) := by
  have f (s : ℝ) : cast X Y s i-cast X Y s j=(X i-X j)+s*(Y i-Y j) := by
    unfold cast
    ring
  rcases lt_trichotomy (Y i) (Y j) with e|e|e
  · filter_upwards [eventually_gt_atTop ((X i-X j)/(Y j-Y i))] with t p
    have g := (div_lt_iff₀ (sub_pos.mpr e)).mp p
    simp only [f]
    right; constructor <;> linarith
  · have d : X i≠X j := fun u=>a (h u e)
    exact .of_forall fun t => by
      simp only [f,e,sub_self,mul_zero,add_zero,and_self]
      rcases lt_or_gt_of_ne d with l|l
      · exact Or.inr (sub_neg.mpr l)
      exact Or.inl (sub_pos.mpr l)
  filter_upwards [eventually_gt_atTop ((X j-X i)/(Y i-Y j))] with t p
  have g := (div_lt_iff₀ (sub_pos.mpr e)).mp p
  simp only [f]
  left; constructor <;> linarith

lemma next_order (h : Chords.Unique X Y) :
    ∃ t,Ordered (cast X Y t) (cast X Y (t+1)) := by
  have d : ∀ᶠ t in atTop, Ordered (cast X Y t) (cast X Y (t+1)) := by
    refine eventually_all.mpr fun i=>eventually_all.mpr fun j=>?_
    by_cases e : i=j
    · exact .of_forall fun _ z => (z e).elim
    exact (late_sign h e).mono fun _ a _=>a
  exact d.exists

lemma project {a o c : ι} (n : Design m X Y a o c) (p : ∀ i,0<m i) :
    ∃ t : ℝ, Function.Injective (cast X Y t) ∧ ¬∃ r : ℝ,Pulls m (cast X Y t) r := by
  obtain ⟨t,h⟩ := next_order n.unique
  have e : Function.Injective (cast X Y t) := by
    intro i j k
    by_contra bad
    rcases h i j bad with d|d <;> linarith [d.1]
  by_cases f : ∃ r : ℝ,Pulls m (cast X Y t) r
  · refine ⟨t+1,?_,?_⟩
    · intro i j k
      by_contra bad
      rcases h i j bad with d|d <;> linarith [d.2]
    obtain ⟨r,w⟩ := f
    rintro ⟨s,b⟩
    obtain ⟨ax,ay,bx,by0,cx,cy⟩ := n.normalized
    have ne : cast X Y t o < cast X Y t a := by simp [cast,ax,ay,bx,by0]
    obtain ⟨v,_,l⟩ := moulton p h w b ne
    have h₁ := l a o
    have h₂ := l c o
    simp only [cast,ax,ay,bx,by0,cx,cy,mul_zero,add_zero,sub_zero,mul_one,zero_add] at h₁ h₂
    rw [←h₁] at h₂
    linarith
  exact ⟨t,e,f⟩

end Beam
