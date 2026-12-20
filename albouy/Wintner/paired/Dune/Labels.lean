module

public import Dune.Geometry

@[expose] public section
noncomputable section
namespace Dune
open Set Filter Topology Four Tilt Harbor Ferry Brine
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable {n₀ n₁ : ℕ} {l r₀ r₁ : ℝ→ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {D P Q R E : V ℝ} {l₁ l₂ : ℝ}
variable {k h₀ : ι} {e g₀ : Stern.Edge}
structure Quad (u:Row ι ℝ) (o i j k:ι) : Prop where
  apart : o≠i
  same : u i=u o
  all : ∀ l,l=o ∨ l=i ∨ l=j ∨ l=k
  apex : (u j-u o) ⨯₃ (u k-u o)≠0

namespace Quad
variable (g:Quad u o i j k)
include g

lemma swap : Quad u o i k j where
  apart := g.apart
  same := g.same
  all := fun r=>by have := g.all r;tauto
  apex := by rw [←cross_anticomm];exact neg_ne_zero.mpr g.apex

lemma jo : u j≠u o := by
  intro t;apply g.apex;rw [t,sub_self,map_zero];rfl

lemma jk : u j≠u k := by
  intro t;apply g.apex;rw [t,cross_self]

lemma oj : o≠j := fun h=>g.jo (congrArg u h.symm)
lemma ij : i≠j := fun h=>g.jo ((congrArg u h.symm).trans g.same)
lemma sep : j≠k := fun h=>g.jk (congrArg u h)

lemma only_j (a:u h₀=u j) : h₀=j := by
  rcases g.all h₀ with r|r|r|r
  · rw [r] at a;exact (g.jo a.symm).elim
  · rw [r,g.same] at a;exact (g.jo a.symm).elim
  · exact r
  · rw [r] at a;exact (g.jk a.symm).elim

lemma pair : Pair u o i where
  apart := g.apart
  same := g.same
  alone := by
    intro r a
    rcases g.all r with t|t|t|t
    · exact .inl t
    · exact .inr t
    · rw [t] at a;exact (g.jo a).elim
    · rw [t] at a;exact (g.swap.jo a).elim

lemma small : Skiff.Small u := by
  intro r s p h b d
  rcases g.all r with t|t|t|t
  · subst r
    rcases g.pair.alone s h with l|l
    · exact (p l.symm).elim
    rw [l];exact g.pair.alone _ d
  · subst r
    rw [g.same] at h d
    rcases g.pair.alone s h with l|l
    · rw [l,or_comm];exact g.pair.alone _ d
    exact (p l.symm).elim
  · rw [t] at h d ⊢;exact .inl (g.only_j d)
  · rw [t] at h d ⊢;exact .inl (g.swap.only_j d)

end Quad

end Dune
