module

public import ThreeBody.SpatialBurrauMoving

/-! # Two-sided escape without symmetry of the input -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

/-- All data needed from a finite calculation, in physical coordinates. -/
def FiniteLeg (D : Set ℝ) (F : ℝ → Triple3) : Prop :=
  (∀ t ∈ Icc (0:ℝ) 72, t ∈ D ∧ Newton.Apart (F t) (1/2500)) ∧
  Newton.Burrau.Exit (F 72) (deriv F 72)

/-- A finite result for one initial condition, with the physical solution
quantified explicitly. -/
def Reaches (Q V : Triple3) : Prop :=
  ∀ {D : Set ℝ} {F : ℝ → Triple3}, MaximalFlight masses Q V D F → FiniteLeg D F

def ReachesBox (ε : ℚ) : Prop :=
  ∀ {Q V : Triple3} {D : Set ℝ} {F : ℝ → Triple3}, MaximalFlight masses Q V D F →
    Newton.At (starting ε) D F → FiniteLeg D F

lemma ReachesBox.specialize {ε : ℚ} (h : ReachesBox ε) (p : Nearby (ε:ℝ) Q V) :
    Reaches Q V := fun H => h H (p.at_launch H)

theorem test_reaches {gs : List Newton.Panel} (h : Newton.Burrau.test gs = true) :
    ReachesBox Newton.Burrau.noise := by
  intro Q V D F H hb
  exact Newton.Burrau.tube H Newton.Burrau.nearby hb h

lemma Reaches.launch (h : Reaches Q V) (he : masses.energyOf Q V ≤ -12)
    (H : MaximalFlight masses Q V D f) : Launch f D 72 := by
  obtain ⟨ht,hc⟩ := (h H).1 72 (by norm_num)
  exact ⟨⟨_,he,H.flight⟩,ht,hc.ordinary (by norm_num),to_departure (h H).2⟩

lemma Reaches.forward (h : Reaches Q V) (he : masses.energyOf Q V ≤ -12)
    (H : MaximalFlight masses Q V D f) (ht : 0 ≤ t) :
    t ∈ D ∧ Newton.Apart (f t) (1/2500) ∧ (72 ≤ t →
      1/648 < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < 2 ∧ 32+3/2*(t-72) ≤ ‖away (f t)‖) := by
  have ha := attach H he (h H).1 (h H).2
  obtain ⟨hm,hc⟩ := ha.all ht
  refine ⟨hm,hc,fun ht' => ?_⟩
  have hh := (h.launch he H).continue hm ht'
  exact ⟨hh.inside.1,hh.inside.2,hh.progress⟩

/-- With finite control for a launch and its velocity reversal we get a
complete, uniformly collision-free motion, even without time symmetry. -/
theorem Reaches.both (ha : Reaches Q V) (hb : Reaches Q (-V))
    (hq : Sundman.ordinary Q) (he : masses.energyOf Q V ≤ -12)
    (H : MaximalFlight masses Q V D f) (t : ℝ) :
    t ∈ D ∧ Newton.Apart (f t) (1/2500) ∧ (72 ≤ |t| →
      1/648 < ‖pair (f t)‖ ∧ ‖pair (f t)‖ < 2 ∧ 32+3/2*(|t|-72) ≤ ‖away (f t)‖) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]
    exact ha.forward he H ht
  obtain ⟨D',g,G⟩ := spatial masses Q (-V) hq
  obtain ⟨hs,hc,hk⟩ := hb.forward (by rw [flip_energy];exact he) G (neg_nonneg.mpr ht)
  have hh := flip_future hq H G hs
  rw [neg_neg] at hh
  rw [abs_of_nonpos ht,hh.2]
  exact ⟨hh.1,hc,hk⟩

end Burrau

end ThreeBody.Space
