module

public import Axis.Leading

@[expose] public section
noncomputable section
namespace Axis
variable {E Γ : Type} [Field E] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation E Γ} {B : Subfield E} {x y z t : E} {r s : Γ}

variable {ι : Type} {A : Cluster ι B} {R : Rest ι B} {ξ P : E}


open Finset
variable [IsAlgClosed E] [CharZero E]

namespace Cluster
theorem radialF (a : A.Radial) (h : Zone v B) (l : v t<1) (s : v y<1) :
    v (A.F v t y - (A.m 0 * F₀ v t + A.m 1 * F₁ v t * y +
      A.m 2 * F₂ v t * y^2 + A.m 3 * F₃ v t * y^3)) ≤ v y^4 := by
  unfold F m
  simp only [sum_mul,←sum_add_distrib,pow_zero,pow_one]
  apply errors
  intro i hi
  rw [a i hi,one_mul]
  have b := h.le (A.hp i hi)
  have e := noAmplify (h.le (A.hw i hi)) ((F_cubic h l (mulLittle b s)).trans
    (pow_le_pow_left₀ zero_le (noAmplify b le_rfl) 4))
  convert e using 2
  ring

theorem radialG (a : A.Radial) (h : Zone v B) (l : v t<1) (s : v y<1) :
    v (A.G v t y - (A.m 1 * G₀ v t + A.m 2 * G₁ v t * y +
      A.m 3 * G₂ v t * y^2)) ≤ v y^3 := by
  unfold G m
  simp only [sum_mul,←sum_add_distrib,pow_one]
  apply errors
  intro i hi
  rw [a i hi,one_mul]
  have b := h.le (A.hp i hi)
  have g := mulLittle b s
  have e := noAmplify (h.le (B.mul_mem (A.hw i hi) (A.hp i hi)))
    ((truncate3 (G_cubic h l g) g.le (G₃_error h l).left).trans
      (pow_le_pow_left₀ zero_le (noAmplify b le_rfl) 3))
  convert e using 2
  ring
end Cluster

namespace Conflict
variable (u : Conflict v A R ξ y P)
include u
theorem radial_G (a : A.Radial) :
    v (A.G v (ξ^2) y - (A.m 2 * G₁ v (ξ^2) * y + A.m 3 * G₂ v (ξ^2) * y^2)) ≤ v y^3 := by
  have e := Cluster.radialG a u.h u.tiny u.s
  rwa [u.first,zero_mul,zero_add] at e

theorem radial_FG (a : A.Radial) :
    v ((A.F v (ξ^2) y - y*A.G v (ξ^2) y) -
      (A.m 2 * (F₂ v (ξ^2)-G₁ v (ξ^2))*y^2+
       A.m 3 * (F₃ v (ξ^2)-G₂ v (ξ^2))*y^3)) ≤ v y^4 := by
  have e := Cluster.radialF a u.h u.tiny u.s
  rw [u.zeroth,u.first,zero_mul,zero_mul,zero_mul,zero_add,zero_add] at e
  have d := bmul (le_rfl : v y ≤ _) (u.radial_G a)
  rw [←pow_succ'] at d
  convert v.map_sub_le e d using 2
  ring
end Conflict
end Axis
