module

public import Axis.Valued

@[expose] public section
noncomputable section
namespace Axis
open Four Finset
variable {F ι : Type} [Field F] [CharZero F] {D : Derivation ℤ F F}

variable {S : Finset ι} {x d w : ι → F} {i j : ι}

def RankTwo (D : Derivation ℤ F F) (S : Finset ι) (x : ι → F) :=
  ∀ i∈S, ∀ j∈S, x i * D (x j) ≠ x j * D (x i) →
    ∀ k∈S, ∃ a∈still D, ∃ b∈still D, x k=a*x i+b*x j

def Few (D : Derivation ℤ F F) (S : Finset ι) (d : ι → F) :=
  ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ),
    (∀ r∈still D, r≠0 → v r=1) → (S.filter fun i => v (d i)<1).card ≤ 4

structure Sheet (D : Derivation ℤ F F) (S : Finset ι) (x d w : ι→F) : Prop where
  fixed : ∀ i∈S, w i∈still D
  nz : ∀ i∈S, w i≠0
  roots : ∀ i∈S, (d i)^2=1+(x i)^2
  apart : ∀ i∈S, d i≠0
  points : Set.InjOn (fun i => x i^2) S
  size : S.card≤6
  few : Few D S d
  rank : RankTwo D S x
  f : ∑ i∈S, lineWeight w d x i=0
  g : ∑ i∈S, lineWeight w d (fun i => D (x i)) i=0

theorem d_square {d x : F} (e : d^2=1+x^2) : d*D d=x*D x := by
  have g := congrArg D e
  rw [D.leibniz_pow,map_add,D.map_one_eq_zero,D.leibniz_pow] at g
  simp only [two_smul,smul_eq_mul,zero_add] at g
  linear_combination g/2

theorem next_root {d x : F} (e : d^2=1+x^2) (a : D x≠0) : D d≠0 := by
  intro n
  have z := (d_square (D:=D) e).symm
  rw [n,mul_zero] at z
  exact a (by rw [(mul_eq_zero.mp z).resolve_right a,map_zero])

theorem area_deriv {x d w : F} (e : d^2=1+x^2) (n : d≠0) (b : w∈still D) :
    D (w*x/d) = w*D x/d^3 := by
  rw [D.leibniz_div,D.leibniz,show D w=0 from b,smul_zero,add_zero]
  simp only [smul_eq_mul]
  field_simp
  linear_combination w*D x*e - w*x*d_square (D:=D) e

namespace Sheet
variable (s : Sheet D S x d w)
include s

theorem support : ∑ i∈S, w i*x i/d i ∈ still D := by
  rw [still_iff,map_sum]
  refine (sum_congr rfl ?_).trans s.g
  intro k hk
  exact area_deriv (s.roots k hk) (s.apart k hk) (s.fixed k hk)
end Sheet
end Axis
