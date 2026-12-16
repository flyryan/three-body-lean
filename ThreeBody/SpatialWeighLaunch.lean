module

public import ThreeBody.SpatialWeighData

/-! # Weighing any noncollinear, nonequilateral triangle without knowing total mass -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


lemma Strict.transfer (hs : Strict P) (hr : distances P = distances Q) : Strict Q := by
  change (‖a P‖,‖b P‖,‖c P‖) = (‖a Q‖,‖b Q‖,‖c Q‖) at hr
  simp only [Prod.mk.injEq] at hr
  simpa only [Strict,hr.1,hr.2.1,hr.2.2] using hs

/-- The gravitational parameters are unique from nine scalar readings.
There is no fixed total mass, common plane, zero velocity or energy assumption. -/
theorem parameters (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hs : Strict P) (hn : ¬Equilateral P) (hr : distances P = distances Q)
    (hv : distances V = distances W) (hb : Bends f = Bends g) :
    Parameters M = Parameters N := by
  have h := Sides.dynamics H hs.ordinary
  have k := Sides.dynamics K (hs.transfer hr).ordinary
  obtain ⟨ha,hb',hc⟩ := slide H
  have hj := hs.area_pos
  rw [←ha,←hb',←hc] at hj
  have hu : ¬(sizeA (observed f) = sizeB (observed f) ∧
      sizeB (observed f) = sizeC (observed f)) := by
    rw [ha,hb',hc]
    exact hn
  obtain ⟨h₁,h₂,h₃⟩ := recover h k (scaled_sum M) (scaled_sum N)
    (same_lengths H K hr hb) (same_speeds H K hv) hj hu
  exact Prod.ext h₂ (Prod.ext h₃ h₁)

theorem mass_eq (hc : M.G = N.G) (hp : Parameters M = Parameters N) : M = N := by
  simp only [Parameters,Prod.mk.injEq,hc,mul_right_inj' N.grav.ne'] at hp
  obtain ⟨h₁,h₂,h₃⟩ := hp
  cases M
  cases N
  simp_all

theorem weigh (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hs : Strict P) (hn : ¬Equilateral P) (hr : distances P = distances Q)
    (hv : distances V = distances W) (hb : Bends f = Bends g) (hc : M.G=N.G) : M=N :=
  mass_eq hc (parameters H K hs hn hr hv hb)

/-- When both launches are from rest, the three relative speeds are known. -/
theorem rest (H : MaximalFlight M P 0 D f) (K : MaximalFlight N Q 0 F g)
    (hs : Strict P) (hn : ¬Equilateral P) (hr : distances P = distances Q)
    (hb : Bends f = Bends g) (hc : M.G=N.G) : M=N :=
  weigh H K hs hn hr rfl hb hc

end ThreeBody.Space.Weighing
