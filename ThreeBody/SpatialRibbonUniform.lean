module

public import ThreeBody.SpatialRibbonSeed
public import ThreeBody.SpatialRibbonUnique

/-! # Physical guarantees for every multiplier and every input perturbation -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space.Newton.Ribbon.SevenRun
open ThreeBody.Release

variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}
  {x l t y : ℝ} {r : ℚ} {m n : ℕ} {ws : List Piece}

/-- Twenty-two independent real perturbations, at any value of the
common velocity multiplier l. All endpoints are included. -/
structure Inputs (e l : ℝ) (M : Masses) (Q V : Triple3) : Prop where
  constants : Family.Parameters e M
  position : Family.Box9 e Q Seven.initial
  velocity : Family.Box9 e V (Seven.velocities l)

lemma Inputs.exact (l : ℝ) (hr : 0 ≤ r) :
    Inputs (r:ℝ) l Seven.masses Seven.initial (Seven.velocities l) :=
  ⟨Family.Parameters.fixed (by exact_mod_cast hr),
    Family.Box9.refl (by exact_mod_cast hr) _,Family.Box9.refl (by exact_mod_cast hr) _⟩

lemma Inputs.ordinary (h : Inputs (r:ℝ) l M Q V) (hr : r ≤ 1/65536) :
    Sundman.ordinary Q :=
  (h.position.clear (by simpa using (Rat.cast_le (K := ℝ)).mpr hr)).ordinary (by norm_num)

def check (m : ℕ) (r : ℚ) (ws : List Piece) :=
  accepts (settings m r) (seed m r) (targets m) 12 ws

structure Result (D : Set ℝ) (F : ℝ → Triple3) (x : ℝ) : Prop where
  domain : Icc (0:ℝ) 12 ⊆ D
  separated : ∀ t ∈ Icc (0:ℝ) 12, Apart (F t) (1/128) ∧ Sundman.ordinary (F t)
  unique : ∃! τ, Record F x τ

/-- No nonzero angular momentum condition. In particular x=0 is included. -/
theorem uniform (hm : 0 < m) (hr : r ≤ 1/65536) (ok : check m r ws = true)
    (hx : |x| ≤ 1) (h : Inputs (r:ℝ) (2*x) M Q V)
    (H : MaximalFlight M Q V D F) : Result D F x := by
  have hq : ‖Q - (seed m r).point (settings m r).size x‖ ≤ ((seed m r).eq:ℝ) := by
    rw [show (settings m r).size = units m from rfl,initial hm]
    simpa only [seed,Rat.cast_mul,Rat.cast_ofNat] using h.position.norm
  have hv : ‖V - (seed m r).rate x‖ ≤ ((seed m r).ev:ℝ) := by
    rw [speed]
    simpa only [seed,Rat.cast_mul,Rat.cast_ofNat] using h.velocity.norm
  obtain ⟨hd,ha,σ,he⟩ := physical (C := settings m r) Family.reference
    (h.constants.near hr) H hx hq hv ok
  norm_num only [settings,Rat.cast_ofNat,Rat.cast_div,Rat.cast_one] at hd ha he
  obtain ⟨τ,ht⟩ := translate hm hx he
  exact ⟨hd,ha,τ,ht,fun _ hj => hj.unique ht⟩

end ThreeBody.Space.Newton.Ribbon.SevenRun
