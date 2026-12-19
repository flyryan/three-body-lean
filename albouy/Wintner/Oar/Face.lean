module

public import Oar.Frame

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a a₁ b₁ c d : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {l j' i' o : ι}

namespace Mode

variable (p : Mode m u b L x y z k a c)
include p

lemma separation (h : Apart u) (i j : ι) :
    ((tag m u i j).2-(tag m u i j).1^2)*(len (u j-u i)^2)^2 =
      ((tall m u y j-tall m u y i)*(offset m u x k j-offset m u x k i))^2 := by
  obtain ⟨l,a,b⟩ := p.coordinate h i j
  dsimp only [spine,width] at l a b
  linear_combination len (u j-u i)^2 * b -
    congrArg (fun t : ℝ=> t^2) a + (offset m u x k j-offset m u x k i)^2*l

lemma split (h : Apart u) (i j : ι) :
    mixed (tag m u i j) ↔ tall m u y i≠tall m u y j ∧ offset m u x k i≠offset m u x k j := by
  by_cases v : i=j
  · subst j
    simp [mixed,tag,profile]
  have a := p.separation h i j
  have w := pow_pos (pow_pos (len_pos (sub_ne_zero.mpr (h j i (Ne.symm v)))) 2) 2
  rw [mixed,←sub_pos,←mul_pos_iff_of_pos_right w,a,sq_pos_iff,mul_ne_zero_iff,
    sub_ne_zero,sub_ne_zero]
  exact and_congr ne_comm ne_comm

lemma mark (h : Apart u) (e : mixed (tag m u i j)) :
    angle u x j-angle u x i=spine k (tag m u i j)/width k (tag m u i j)*
      (offset m u x k j-offset m u x k i) := by
  have a : 0<width k (tag m u i j) := by
    unfold width; unfold mixed at e
    nlinarith [sq_nonneg (k+(tag m u i j).1)]
  obtain ⟨_,l,r⟩ := p.coordinate h i j
  apply mul_right_cancel₀ (sub_ne_zero.mpr ((p.split h i j).mp e).2.symm)
  rw [←l,mul_assoc _ (offset m u x k j-offset m u x k i),←sq,←r,
    ←mul_assoc,div_mul_cancel₀ _ a.ne']


lemma expression (i j : ι) :
    offset m u x k j-offset m u x k i =
      (a-k)*(angle u x j-angle u x i)+c*(angle u y j-angle u y i) := by
  unfold offset layer
  linear_combination p.pitch.second j i

lemma factor {r : ℝ} (e : angle u x j-angle u x i =
    r*(offset m u x k j-offset m u x k i)) :
    angle u y j-angle u y i =
    ((1-(a-k)*r)/c)*(offset m u x k j-offset m u x k i) := by
  have t := p.expression i j
  rw [e] at t
  field_simp [p.pitch.tilt]
  linear_combination -t

lemma slopes (h : g∈bins m u) (w : mixed g) :
    ∃ r s : ℝ, s≠0 ∧ ∀ i j, tag m u i j=g →
      angle u x j-angle u x i=r*(offset m u x k j-offset m u x k i) ∧
      angle u y j-angle u y i=s*(offset m u x k j-offset m u x k i) := by
  let r := spine k g/width k g
  have A (i j) (d : tag m u i j=g) :
      angle u x j-angle u x i=r*(offset m u x k j-offset m u x k i) := by
    subst g; exact p.mark p.pitch.disjoint w
  refine ⟨r,(1-(a-k)*r)/c,?_,fun i j d=>⟨A i j d,p.factor (A i j d)⟩⟩
  obtain ⟨⟨i,j⟩,_,t⟩ := mem_image.mp h
  change tag m u i j=g at t
  have y := p.factor (A i j t)
  intro e
  rw [e,zero_mul,sub_eq_zero] at y
  have r₀ := ((p.split p.pitch.disjoint _ _).mp (t ▸ w)).1
  exact r₀ (by rw [←sub_eq_zero,tall,diff,y,sub_self])

end Mode

end Oar
