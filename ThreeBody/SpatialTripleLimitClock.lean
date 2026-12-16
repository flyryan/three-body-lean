module

public import ThreeBody.SpatialTripleLimitDuration

/-! # A common observation date for every launch within a prescribed tolerance -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}
open Nat.Partrec (Code)
open Nat.Partrec.Code
open Enclosures (gap gap_pos)
variable {c : Code}

variable {d p : ℝ}

structure When (G p t : ℝ) : Prop where
  interior : t∈Ioo (0:ℝ) (date G)
  short : date G-t≤p
  lower : 4*p^3≤9*(date G-t)^2
  upper : G*(date G-t)^2≤14*p^3

theorem Range.locate (h : Range G) (ht : t∈Ioo 0 (date G)) (hr : radius G t=p) :
    When G p t := by
  subst p
  obtain ⟨ha,hb⟩ := h.time_factor ht.2
  obtain ⟨hc,hd⟩ := h.energy_window ht.2 ht.1.le
  have hv := h.down ht.2
  have hu := h.size_pos ht.2
  have hg := h.pos
  refine ⟨ht,hb.trans (div_le_self hu.le hc),?_,?_⟩
  · have hi := pow_le_pow_left₀ (by positivity) ha 2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ)≤9))
    field_simp
    nlinarith only [hd]
  have hi := pow_le_pow_left₀ (sub_pos.mpr ht.2).le hb 2
  refine (mul_le_mul_of_nonneg_left hi hg.le).trans ?_
  field_simp
  nlinarith only [h.moving ht.2]

/-- The time is chosen before the positions or velocities are known.
The perturbations need not share the reference solution's symmetries. -/
theorem common (h : Range G) (hp : 0<p) (hl : p<1) :
    ∃ t, When G p t ∧ radius G t=p ∧ ∀ Q V D f,
      MaximalFlight (masses G h.pos) Q V D f →
      ‖Q-here‖≤p^2/160 → ‖V-speed 1 0‖≤7*p^2/80 →
      Icc 0 t ⊆ D ∧ (∀ u∈Icc 0 t, Sundman.ordinary (f u)) ∧
      Edges (f t) p ∧ diameter (f t)∈Icc (4*p) (5*p) ∧
      (masses G h.pos).spread (f t)∈Icc (16*p^2) (25*p^2) := by
  obtain ⟨t,ht,hr⟩ := h.reach hp hl
  refine ⟨t,h.locate ht hr,hr,?_⟩
  intro Q V D f H hQ hV
  have hh : Nearby G (p^2/10) Q V D f :=
    ⟨h,H,by linarith only [hQ],by linarith only [hV],by positivity⟩
  obtain ⟨hi,hj⟩ := hh.estimates ht.2 (by rw [hr])
  have he := (hj t (right_mem_Icc.mpr ht.1.le)).2.2.1
  rw [hr] at he
  exact ⟨hi,fun u hu => (hj u hu).2.2.2,he,he.size hp h.pos⟩

end TripleLimit
end ThreeBody.Space
