module

public import ThreeBody.SpaceNewtonSecVariation

/-! # Extra light integer checks used in the two-trajectory comparison. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Sec

open Local Search
variable {S N m : ℕ}
variable {p q r l a b c J W : ℕ} {Z U : ℤ}
variable {L : Layout} {R : ℕ} {L₀ : Law} {M₀ : Masses} {δ : ℚ}
variable {g : Sheet} {b₀ : Lens} {i₀ : Pair}
variable {C : Setup} {r₀ : ℚ}
variable {b₁ : Anchor} {r₁ : Bill}
variable {p₀ : Target} {ts : List Target}
variable {G : ℝ → Triple3} {Y₀ : ℝ} {r₂ : Bill}

variable {f f₁ f₂ : ℝ → ℝ → ℝ} {A₀ : Code}

def Soft (R : ℕ) (f : Net) : Prop := totalSpan f ≤ 16*R ∧ 2*netFreq f ≤ R
def Quiet (R : ℕ) (f : Lens) : Prop :=
  Narrow R f.distance 16 ∧ Narrow R f.ratio 1 ∧ Narrow R f.factor 1
instance (R : ℕ) (f : Net) : Decidable (Soft R f) := by unfold Soft; infer_instance
instance (R : ℕ) (f : Lens) : Decidable (Quiet R f) := by unfold Quiet; infer_instance

structure Mild (C : Setup) (g : Sheet) : Prop where
  away : C.away = 1/128
  total : C.model.total ≤ 12
  stride : g.layout.stride ≤ 256
  places : g.layout.places ≤ 100000
  clock : (freq g.span:ℤ) ≤ lo g.span
  atq : Soft C.size g.position
  atv : Soft C.size (nextTime g.position)
  first : Quiet C.size g.optics.1
  second : Quiet C.size g.optics.2.1
  third : Quiet C.size g.optics.2.2

def light (C : Setup) (g : Sheet) : Bool :=
  decide (C.away = 1/128 ∧ C.model.total ≤ 12 ∧ g.layout.stride ≤ 256 ∧
    g.layout.places ≤ 100000 ∧ (freq g.span:ℤ) ≤ lo g.span ∧
    Soft C.size g.position ∧ Soft C.size (nextTime g.position) ∧
    Quiet C.size g.optics.1 ∧ Quiet C.size g.optics.2.1 ∧ Quiet C.size g.optics.2.2)

lemma light_ok (h : light C g = true) : Mild C g := by
  obtain ⟨a,b,c,d,e,f,j,k,l,m⟩ := of_decide_eq_true h
  exact ⟨a,b,c,d,e,f,j,k,l,m⟩

lemma soft {f₀ : Net} (hr : 0 < R) (hp : Soft R f₀) (hx : |x| ≤ 1)
    (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    Bound |x-y| 16 (1/2) (atTime R f₀ x t) (atTime R f₀ y t) := by
  have hs : 0 < (R:ℝ) := by exact_mod_cast hr
  have hb (z : ℝ) (hz : |z| ≤ 1) : ‖atTime R f₀ z t‖ ≤ 16 := by
    rw [atTime,norm_smul,Real.norm_of_nonneg (by positivity),←div_eq_inv_mul,div_le_iff₀ hs]
    exact (net_span _ hz ht).trans (by exact_mod_cast hp.1)
  refine ⟨hb x hx,hb y hy,?_⟩
  rw [atTime,atTime,← smul_sub,norm_smul,Real.norm_of_nonneg (by positivity),
    ←div_eq_inv_mul,div_le_iff₀ hs,mul_right_comm]
  have he : 2*(netFreq f₀:ℝ) ≤ R := by exact_mod_cast hp.2
  exact (net_lip f₀ hx hy ht).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

lemma edges {θ : ℝ} (i : Pair) (h : Bound θ 16 (1/2) P Q) :
    Bound θ 32 1 (edge i P) (edge i Q) := by
  refine ⟨?_,?_,?_⟩
  · linarith only [edge_le i h.left]
  · linarith only [edge_le i h.right]
  rw [← edge_sub]
  linarith only [edge_le i h.rise]

lemma Mild.optic (h : Mild C g) (i : Pair) : Quiet C.size (pick i g.optics) := by
  cases i
  · exact h.first
  · exact h.second
  exact h.third

lemma delta_h (hf : g.Fence C r₀) (hm : Mild C g) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Bound |x-y| (g.long C.size) (g.short C.size)
      (timeValue C.size g.span x) (timeValue C.size g.span y) := by
  have hh : 0 < (C.size:ℝ) := by exact_mod_cast hf.size
  refine scal ?_ ?_ ?_
  · rw [abs_of_pos (hf.span_pos hx)]
    exact (hf.clock hx).2
  · rw [abs_of_pos (hf.span_pos hy)]
    exact (hf.clock hy).2
  simp only [timeValue,Sheet.short,Rat.cast_div,Rat.cast_natCast,Rat.cast_intCast]
  rw [← sub_div,abs_div,abs_of_pos hh,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((sec_ev g.span hx hy).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm.clock) (abs_nonneg _))) hh.le

lemma clock_sec (hf : g.Fence C r₀) (hm : Mild C g) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    Bound |x-y| 1 1 (timeValue C.size g.span x) (timeValue C.size g.span y) := by
  have hh : 0 < (C.size:ℝ) := by exact_mod_cast hf.size
  have hs : (g.long C.size:ℝ) ≤ 1 := by
    simp only [Sheet.long,Rat.cast_div,Rat.cast_natCast]
    rw [div_le_iff₀ hh,one_mul]
    exact_mod_cast hf.small
  exact (delta_h hf hm hx hy).weaken (abs_nonneg _) hs
    ((hf.clock hx).1.trans ((hf.clock hx).2.trans hs))

end Ribbon.Sec

end Newton

end ThreeBody.Space
