module

public import Keel.Zero

@[expose] public section
noncomputable section
namespace Keel
open Set Filter Topology Polynomial

open Four Tilt
open Horizon hiding angle
open Beam Finset Ridge Wake Sail Loom Shadow
open scoped Matrix Classical
open Pier
variable {m X Y Z T W : Label→ℝ} {i j : Label} {P : Label→Label→ℝ}
  {L : Grid Label}
variable {u b : Row Label ℝ} {x y z : V ℝ} {k a : ℝ} {g : Profile}
variable {q v : ℝ → Row Label ℝ} {I : Set ℝ}
variable {τ : Equiv.Perm Label} {o : Bool} {r s : ℝ}
local notation "A₁" => (site m u x)
local notation "B₁" => (site m u y)
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))

open Lath
variable {e : Slot}

variable (p : Frame m (site m u x) (site m u y) Z L)
variable (u₀ : Shuttle.Special m u b L x y z k a τ o)
include p u₀

omit u₀ in
lemma oblique : ∃ i j, A₁ j≠A₁ i ∧ B₁ j≠B₁ i := by
  obtain ⟨s,t,v⟩ := p.varied
  by_contra! e
  have d : ∀ i j, B₁ j≠B₁ i → A₁ j=A₁ i := fun i j q=>by
    by_contra r
    exact q (e i j r)
  have f (i : Label) : A₁ i=A₁ t := by
    by_cases a : B₁ i=B₁ t
    · exact (d s i (by rw [a];exact Ne.symm v)).trans (d t s v)
    exact d t i a
  exact p.base (by simp [area,f L.o,f L.a,f L.c])

lemma active :
    ∃ g∈bins m u,mixed g ∧ 0<weight m u A₁ B₁ g ∧ 0<share a k g := by
  obtain ⟨i,j,h,t⟩ := oblique p
  have n : i≠j := by rintro rfl;exact t rfl
  have x₀ : angle u x j≠angle u x i := by
    apply sub_ne_zero.mp
    simpa only [site,diff] using sub_ne_zero.mpr h
  have y₀ : angle u y j≠angle u y i := by
    apply sub_ne_zero.mp
    simpa only [site,diff] using sub_ne_zero.mpr t
  have g := u₀.deck
  have l : 0<base u (i,j) := positive g n
  refine ⟨group m u (i,j),tagged m u i j,?_,?_,?_⟩
  · rw [group,Loom.which g y₀,angle_mixed g.distinct]
    exact div_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr x₀))
      (abs_ne_zero.mpr (sub_ne_zero.mpr y₀))
  · unfold weight Loft.total Loft.strip
    apply sum_pos'
    · intro b _
      split
      · exact nonnegative p u₀ _
      exact le_rfl
    refine ⟨(i,j),mem_univ _,?_⟩
    rw [ite_eq_left rfl]
    change 0<bias m u A₁ B₁ (i,j) * along u A₁ (i,j)
    rw [item]
    have f := p.positiveX
    have x₁ : 0<(A₁ j-A₁ i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    have y₁ : 0<(B₁ j-B₁ i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr t)
    exact mul_pos (mul_pos (mul_pos (div_pos (mul_pos
      (mul_pos (p.mass _) (p.mass _)) (by norm_num)) (by positivity)) x₁) y₁)
      (pow_pos (inv_pos.mpr l) _)
  rw [←(sizes g (e:=(i,j)) n).1,along]
  exact sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr h) l.ne')

end Keel
