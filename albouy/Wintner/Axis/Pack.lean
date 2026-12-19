module

public import Axis.Reduced

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {s₀ : Finset ι} {X d w : ι → E} {P : E} {i j : ι}
open Finset
variable {f a c : ι→E} {ξ : E}

namespace Scene
variable (k : Scene v B s₀ X d w P ξ y f a c)
include k

variable [IsAlgClosed E] [CharZero E]

def left (u : Scene v B s₀ X d w P ξ y f a c) : Cluster ι B where
  set := ordered v s₀ d
  w i := poleWeight v ξ y (f i) (a i) (c i) (d i) (w i)
  a i := a i*f i
  p i := c i/a i
  ne := by
    obtain ⟨i,u,h⟩ := u.pole.small
    exact ⟨i,mem_filter.mpr ⟨u,h⟩⟩
  cap := u.pole.four
  hw _ h := (u.active h).weight
  ha _ h := (u.active h).fixedT
  hp _ h := (u.active h).fixedY
  wn _ h := (u.active h).weight_nz
  an _ h := mul_ne_zero (u.active h).an (u.active h).fnz
  inj := u.p_inj

def right (u : Scene v B s₀ X d w P ξ y f a c) : Rest ι B where
  set := outside v s₀ d
  w i := carried v (f i) (X i) (d i) (w i)
  a := f
  b := a
  c := c
  hw i h := by
    have p := (mem_filter.mp h).1
    exact (u.regular h).weight u.pole.h (u.localized p) (u.pole.dist i p)
      (u.pole.weights i p)
  ha i h := u.regular h
  hb i h := u.ha i (mem_filter.mp h).1
  hc i h := u.hc i (mem_filter.mp h).1
  wn i h := by
    have p := (mem_filter.mp h).1
    exact (u.regular h).weight_ne u.pole.h (u.localized p) (u.pole.apart i p)
      (u.pole.nonzero i p)
  inj r _ p _ q := u.reg_inj r p q

theorem val₁ :
    k.left.F v (ξ^2) y = ξ * ∑ i∈ordered v s₀ d, w i*X i/d i := by
  rw [mul_sum]
  exact sum_congr rfl (fun i hi => (k.active hi).val)

theorem val₂ :
    k.right.F v (ξ^2) y = ∑ i∈outside v s₀ d, w i*X i/d i := by
  apply sum_congr rfl
  intro i hi
  have p := (mem_filter.mp hi).1
  have e : k.right.z (ξ^2) y i=X i := (k.repr i p).symm
  rw [e]
  exact (k.regular hi).val k.pole.h (k.localized p) (k.pole.dist i p) (k.pole.apart i p)

theorem grad₁ :
    k.left.G v (ξ^2) y = ξ^3 * ∑ i∈ordered v s₀ d, lineWeight w d c i := by
  rw [mul_sum]
  exact sum_congr rfl (fun i hi => (k.active hi).grad)

theorem grad₂ :
    k.right.G v (ξ^2) y = ∑ i∈outside v s₀ d, lineWeight w d c i := by
  apply sum_congr rfl
  intro i hi
  have p := (mem_filter.mp hi).1
  have e : k.right.z (ξ^2) y i=X i := (k.repr i p).symm
  rw [e]
  exact (k.regular hi).grad k.pole.h (k.localized p) (k.pole.apart i p)
end Scene
end Axis
