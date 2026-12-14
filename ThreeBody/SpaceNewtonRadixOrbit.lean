module

public import ThreeBody.SpaceNewtonRadixTravel
public import ThreeBody.SpaceNewtonBurrauFinish

/-! # Complete reduction of the at-rest and nearby orbits to a chain of integer checks. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

variable {a₀ a₁ : Box}

theorem Ledger.flight (hb : Ledger a₀ a₁)
    (H : MaximalFlight Seven.masses Q V D F) (ha : At a₀ D F) :
    At a₁ D F ∧ ∀ t ∈ Icc (a₀.time:ℝ) (a₁.time:ℝ), t ∈ D ∧ Apart (F t) (1/2500) := by
  induction hb with
  | @step a b g he =>
    obtain ⟨hc,hf⟩ := (Bool.and_eq_true _ _).mp he
    have hg := Tile.paid_of_check hc
    have hd : (0:ℚ) < 1/2500 := by norm_num
    refine ⟨Burrau.fits_ok (hg.next hd Burrau.model_ok H ha) hf,?_⟩
    have ht : (g.after a).time = b.time := linked_time he
    rw [←ht]
    intro t hu
    have hx := hg.course hd Burrau.model_ok H ha hu
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hx
  | @join a b c _ _ ih₁ ih₂ =>
    obtain ⟨h₁,f₁⟩ := ih₁ ha
    obtain ⟨h₂,f₂⟩ := ih₂ h₁
    refine ⟨h₂,?_⟩
    intro t ht
    rcases le_total t (b.time:ℝ) with h|h
    · exact f₁ t ⟨ht.1,h⟩
    exact f₂ t ⟨h,ht.2⟩

/-- Every real time in [0,72] lies in the classical part of the flight.
The last sample supplies the four strict or one-sided escape inequalities. -/
theorem Ledger.wide (hc : Ledger release Burrau.terminal)
    (H : MaximalFlight Seven.masses Q V D F) (hb : At release D F) :
    (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Apart (F t) (1/2500)) ∧
    Burrau.Exit (F 72) (deriv F 72) := by
  obtain ⟨ha,hu⟩ := hc.flight H hb
  refine ⟨?_,Burrau.terminal_exit ha.close⟩
  change ∀ t ∈ Icc ((0:ℚ):ℝ) ((72:ℚ):ℝ), _ at hu
  simpa only [Rat.cast_zero,Rat.cast_ofNat] using hu

lemma launch_in_release : Burrau.fits Burrau.launch release = true := by decide +kernel

theorem Ledger.from_box (hc : Ledger release Burrau.terminal)
    (H : MaximalFlight Seven.masses Q V D F) (hb : At Burrau.launch D F) :
    (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Apart (F t) (1/2500)) ∧
    Burrau.Exit (F 72) (deriv F 72) :=
  hc.wide H (Burrau.fits_ok hb launch_in_release)

theorem Ledger.exact (hc : Ledger release Burrau.terminal)
    (H : MaximalFlight Seven.masses Seven.initial (Seven.velocities 0) D F) :
    (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Apart (F t) (1/2500)) ∧
    Burrau.Exit (F 72) (deriv F 72) :=
  hc.from_box H (Burrau.at_launch H)

end Radix

end Newton

end ThreeBody.Space
