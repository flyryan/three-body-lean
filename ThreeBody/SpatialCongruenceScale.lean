module

public import ThreeBody.SpatialCongruenceOrbit

/-! # A length and mass scaling that preserves the complete size record -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

variable {s : ℝ} {N L : Masses}

/-- Change the unit of length, compensate the mass scale so that every
moment of inertia is unchanged, then choose gravity to preserve time. -/
structure Scale (s : ℝ) (M N : Masses) : Prop where
  pos : 0 < s
  one : N.m₁ = M.m₁/s^2
  two : N.m₂ = M.m₂/s^2
  three : N.m₃ = M.m₃/s^2
  grav : N.G = s^5*M.G

namespace Scale

def rescale (M : Masses) (hs : 0 < s) : Masses :=
  ⟨M.m₁/s^2,M.m₂/s^2,M.m₃/s^2,s^5*M.G,div_pos M.h₁ (by positivity),
   div_pos M.h₂ (by positivity),div_pos M.h₃ (by positivity),mul_pos (by positivity) M.grav⟩

theorem exists_at (M : Masses) (hs : 0 < s) : Scale s M (rescale M hs) :=
  ⟨hs,rfl,rfl,rfl,rfl⟩

theorem prescribe (M : Masses) (ht : 0 < t) : ∃ s N, Scale s M N ∧ N.G=t := by
  have hp := div_pos ht M.grav
  let s := (t / M.G) ^ ((1:ℝ)/5)
  have hs : 0 < s := Real.rpow_pos_of_pos hp _
  refine ⟨s,rescale M hs,exists_at M hs,?_⟩
  change s^5 * M.G = t
  rw [show s^5 = t/M.G by
    unfold s
    rw [← Real.rpow_mul_natCast hp.le,show (1:ℝ)/5 * ↑(5:ℕ) = 1 by norm_num,Real.rpow_one],
    div_mul_cancel₀ _ M.grav.ne']

variable (h : Scale s M N)
include h

lemma total : N.total = M.total/s^2 := by
  rw [Masses.total,h.one,h.two,h.three,Masses.total]
  ring

lemma symm : Scale s⁻¹ N M := by
  have hs := h.pos
  refine ⟨inv_pos.mpr hs,?_,?_,?_,?_⟩
  · rw [h.one];field_simp
  · rw [h.two];field_simp
  · rw [h.three];field_simp
  rw [h.grav];field_simp

lemma trans (k : Scale t N L) : Scale (t*s) M L := by
  refine ⟨mul_pos k.pos h.pos,?_,?_,?_,?_⟩
  · rw [k.one,h.one]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
    ring
  · rw [k.two,h.two]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
    ring
  · rw [k.three,h.three]
    simp only [div_eq_mul_inv,mul_inv_rev,mul_pow]
    ring
  rw [k.grav,h.grav];ring

theorem equal (hg : M.G=N.G) : s = 1 ∧ M = N := by
  have hs := h.pos
  have hp : s^5 = (1:ℝ)^5 := mul_right_cancel₀ M.grav.ne'
    (by rw [←h.grav,one_pow,one_mul,hg])
  have he := (pow_left_inj₀ hs.le zero_le_one (by decide : 5 ≠ 0)).mp hp
  have hh := h.one
  have hk := h.two
  have hi := h.three
  simp only [he,one_pow,div_one] at hh hk hi
  cases M;cases N
  simp_all

end Scale

end ThreeBody.Space.Congruence
