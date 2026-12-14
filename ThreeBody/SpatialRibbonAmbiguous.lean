module

public import ThreeBody.SpatialRibbonStream
public import ThreeBody.SpaceNewtonDecodeAlias

/-! # One exact reading can correspond to two different physical launches -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

open Recover

theorem bridge (hm : 0 < m) : Bridge (units m) (targets m) (count m) := by
  intro i F x t h
  simp only [selected,at_index] at h ⊢
  have ht := h.time
  have hd := h.dist
  simp only [target,scaled_eq hm,tolerance_eq] at ht hd
  unfold pickOutput output
  split
  · exact ht
  exact hd

lemma launch_continuous :
    Continuous (fun x : ℝ => Seven.velocities (2*x)) := by
  have hh : ∀ x : ℝ, Seven.velocities (2*x) = x • Seven.velocities 2 := by
    intro x
    ext i <;> fin_cases i <;> norm_num [Seven.velocities,Seven.vector,Prod.smul_mk] <;> ring
  simp only [hh]
  exact continuous_id.smul continuous_const

/-- For any one of the fourteen slots, one true physical reading
is shared by a positive and a negative launch multiplier more than
one unit apart. The two witnesses may depend on the slot. -/
theorem ambiguity (hm : 0 < m) (hr : r ∈ Icc (0:ℚ) (1/65536))
    (ok : verify m r ws = true) (i : Index) :
    let p := (Nominal.proposed (row i)).label
    ∃ x ∈ Ioo (-1:ℝ) (-1/4), ∃ y ∈ Ioo (1/4:ℝ) 1, 1 < 2*y-2*x ∧
      ∃ w : ℝ, Witness Seven.masses Seven.initial (Seven.velocities (2*x)) i p w ∧
        Witness Seven.masses Seven.initial (Seven.velocities (2*y)) i p w := by
  have h := Inputs.exact 0 hr.1
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ok
  have hh := one_fails (b₁ := seed m r) (C := settings m r) Family.reference
    (h.constants.near hr.2) (h.ordinary hr.2) launch_continuous.continuousOn
    (by
      intro x _
      rw [show (settings m r).size = units m from rfl,initial hm]
      simpa only [seed,Rat.cast_mul,Rat.cast_ofNat] using h.position.norm)
    (by
      intro x _
      rw [speed]
      simpa only [seed,Rat.cast_mul,Rat.cast_ofNat] using (Inputs.exact (2*x) hr.1).velocity.norm)
    ha hb (count m) (bridge hm) i
  simpa only [selected,at_index,target] using hh

end ThreeBody.Space.Newton.Ribbon.SevenRun
