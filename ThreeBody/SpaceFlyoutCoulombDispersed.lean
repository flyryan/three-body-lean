module

public import ThreeBody.SpaceFlyoutCoulombScalarFit

/-! # In complete dispersal the limit of any second difference gives the energy -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Sundman (kappa kappa_pos)
open Flyout (innerMass outerMass inner_pos outer_pos)
variable {h u v₀ : ℝ} {z : ℝ → Phase}

namespace Echo
variable {z₁ z₂ p q p₀ q₀ p₁ p₂ v₁ v₂ : ℝ → ℝ}
  {k k₁ k₂ b₁ b₂ x₁ x₂ y₁ y₂ σ τ η ε δ h u l β α C₀ : ℝ}
  {w₀ : ℕ → ℝ}
open Detection (rho innerRadius outerRadius positive_gravity)
open BoundedPair (binding binding_pos)
variable {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {W' : E}

open Inertia (Reading Fate Mode Report Listed Named Shows Facts Pace Distances)
local notation "rot" => Ejection.Cycle.next
variable {m : Mode} {Q' V' : Triple3} {U' : E}

def Dispersed (f : ℝ → Triple3) :=
  Tendsto (lengthAt f) atTop atTop ∧ Tendsto (lengthAt (rot f)) atTop atTop ∧
    Tendsto (lengthAt (rot (rot f))) atTop atTop

def Split : Mode → Prop
  | .hyperbolic | .parabolic | .hyperbolicParabolic _ => True
  | _ => False

lemma dispersed (h : Distances M f m) (hs : Split m) : Dispersed f := by
  obtain ⟨i,j,k,h₁,h₂,h₃,hp⟩ := h
  cases i <;> cases j <;> cases k <;> simp only [Inertia.pattern,Option.some.injEq,
    reduceCtorEq] at hp <;> subst m
  all_goals first | exact False.elim hs | exact ⟨h₁.1,h₂.1,h₃.1⟩ |
      exact ⟨h₁.grows,h₂.grows,h₃.grows⟩ | exact ⟨h₁.grows,h₂.grows,h₃.1⟩ |
      exact ⟨h₁.grows,h₂.1,h₃.grows⟩ | exact ⟨h₁.1,h₂.grows,h₃.grows⟩

namespace Dispersed
variable (j : Dispersed f)
include j

lemma free : ∀ᶠ t in atTop, Sundman.ordinary (f t) := by
  filter_upwards [j.1.eventually (eventually_gt_atTop (0:ℝ)),j.2.1.eventually
    (eventually_gt_atTop (0:ℝ)),j.2.2.eventually (eventually_gt_atTop (0:ℝ))] with t hl hm hn
  exact (ordinary_edges _).mpr ⟨norm_pos_iff.mp hn,norm_pos_iff.mp hl,norm_pos_iff.mp hm⟩

lemma potential (M : Masses) : Tendsto (fun t => M.binding (f t)) atTop (𝓝 0) := by
  have hi := ((j.2.2.const_div_atTop (M.G*M.m₁*M.m₂)).add
    (j.1.const_div_atTop (M.G*M.m₂*M.m₃))).add (j.2.1.const_div_atTop (M.G*M.m₁*M.m₃))
  rw [add_zero,add_zero] at hi
  refine hi.congr fun t => ?_
  rw [Masses.binding,norm_sub_rev (f t).2.2 (f t).1]
  rfl

theorem energy (H : Flight M e D f) (hd : Ici 0 ⊆ D) (hh : 0 < h) :
    Tendsto (bend h (inertiaAt M f)) atTop (𝓝 (4*e*h^2)) := by
  have hp := (((j.potential M).const_add (2*e)).const_mul 2)
  rw [add_zero,show 2*(2*e) = 4*e by ring] at hp
  apply bend_converges (q:=fun t => 2*dilationAt M f t) _ hp hh
  filter_upwards [eventually_ge_atTop (0:ℝ),j.free] with t ht ho
  exact ⟨(dilated H (hd ht)).1,(dilation_rate H (hd ht) ho).const_mul 2⟩

lemma level (H : Flight M e D f) (hd : Ici 0 ⊆ D) (hh : 0 < h) :
    Level h (inertiaAt M f) :=
  ⟨⟨_,j.energy H hd hh⟩,⟨_,j.energy H hd (by positivity)⟩⟩

end Dispersed

end Echo

end Tidal.LongRange

end ThreeBody.Space
