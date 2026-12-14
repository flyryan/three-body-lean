module

public import ThreeBody.SpaceNewtonRadixLedger

/-! # Arithmetic premises for a polynomial orbit and its error envelope. -/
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

namespace Tile
open Local Search
variable {g : Tile} {L : Law} {J : Whole} {a₀ a₁ : Box} {γ : ℚ} {r : Bodies Word}

structure Guarded (γ : ℚ) (g : Tile) (r : Bodies Word) : Prop where
  floor : γ ≤ g.guard r.1
  secure : g.guard r.1 + 2*g.dq + g.error/γ ≤ g.lower r.1
  ratio : (r.2.1.code g.spec).mass ≤ g.scale
  factor : (r.2.2.code g.spec).mass ≤ g.scale

lemma guarded_of_ready (h : g.ready γ r = true) : Guarded γ g r := by
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

structure Paid (L : Law) (γ : ℚ) (a₀ : Box) (g : Tile) : Prop extends g.Safe where
  circuit_ok : g.polynomials (clear L) = true
  scale_pos : 0 < g.scale
  ticks_pos : 0 < g.ticks
  ticks_le : g.ticks ≤ g.scale
  floors : All3 (Guarded γ g) g.uvw
  pricing : (g.price L γ a₀).Fits g.meter

lemma paid_of_check (hg : g.check L γ a₀ = true) : Paid L γ a₀ g := by
  simp only [check,guards,covered,Bool.and_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨hu,hc⟩,⟨⟨⟨hp,hq⟩,ht⟩,hw⟩⟩,hf⟩ := hg
  exact ⟨safe hu,hc,hp,hq,ht,all3 (fun _ h => guarded_of_ready h) hw,hf⟩

variable (hg : Paid L γ a₀ g)

lemma dq_nn (g : Tile) : 0 ≤ (g.dq:ℝ) := by unfold dq; positivity

include hg

lemma Paid.span_pos : 0 < g.span := by
  exact div_pos (by exact_mod_cast hg.ticks_pos) (by exact_mod_cast hg.scale_pos)

lemma Paid.span_bound : |(g.span:ℝ)| ≤ 1 := by
  rw [abs_of_pos (Rat.cast_pos.mpr hg.span_pos),← Rat.cast_one, Rat.cast_le]
  exact (div_le_one (by exact_mod_cast hg.scale_pos : (0:ℚ) < g.scale)).mpr
    (by exact_mod_cast hg.ticks_le)

omit hg in
lemma clock (g : Tile) (t : ℝ) :
    Code.Says g.chart.bits g.chart.stride 0 t g.clockCode (g.ticks:ℝ) := by
  rw [clockCode,←Int.cast_natCast]
  exact Code.says_const _

lemma Paid.chart_pos : 0 < g.chart.bits := hg.spec.pos

lemma Paid.lens (i : Pair) :
    Lens.test g.chart.screen g.scale g.clockCode
      (pick i g.edges) (map3 (Word.code g.spec) (pick i g.uvw)) = true := by
  have hc := hg.circuit_ok
  simp only [polynomials,circuit,Bool.and_eq_true] at hc
  cases i
  · exact hc.1.1.1
  · exact hc.1.1.2
  exact hc.1.2

def defect (L : Law) (g : Tile) := Ribbon.balance (clear L) g.scale
  (zip3 filledForce g.edges g.lenses) g.secondCode

lemma Paid.vector :
    vectorPass g.chart.screen (g.defect L).1 = true ∧
    vectorPass g.chart.screen (g.defect L).2.1 = true ∧
    vectorPass g.chart.screen (g.defect L).2.2 = true := by
  have hc := hg.circuit_ok
  simp only [polynomials,circuit,Bool.and_eq_true] at hc
  exact ⟨hc.2.1.1,hc.2.1.2,hc.2.2⟩

end Tile

end Radix

end Newton

end ThreeBody.Space
