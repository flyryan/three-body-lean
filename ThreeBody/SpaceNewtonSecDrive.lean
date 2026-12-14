module

public import ThreeBody.SpaceNewtonSecRange

/-! # Sensitivity of the projected force defect on one edge. -/
@[expose] public section
noncomputable section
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

lemma epsilon (g : Sheet) (R : ℕ) : 0 ≤ (g.layout.error R:ℝ) := by
  rw [Layout.error_eq]; positivity

lemma floors (hf : g.Fence C r₀) (hm : Mild C g) (i : Pair)
    (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    1/128 ≤ ‖separation C.size g i x t‖ ∧ 0 ≤ atScale C.size (optic g i) x t := by
  have hh := hf.guard i
  rw [hm.away] at hh
  have h₁ := (hf.spec i hx ht).2.1
  have h₂ := hf.radius
  have h₃ := ((Rat.cast_le (K:=ℝ)).mpr (hf.secure i).2.1).trans
    (atScale_low (optic g i) C.size hx ht)
  have h₄ := div_nonneg (epsilon g C.size) hf.away.le
  simp only [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_one] at h₃ hh
  constructor
  · change 1/128 ≤ ‖edge i (g.run C.size x t)‖
    linarith only [hh,h₁,h₂]
  linarith only [h₃,h₄,hh,h₂]

lemma force_edge (hf : g.Fence C r₀) (hm : Mild C g) (i : Pair)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    let k := C.size
    let ε := (g.layout.error k:ℝ)
    let H := timeValue k g.span
    Bound |x-y| (10^13*ε) (10^16*ε)
      (pick i (g.drive k x t) - H x^2 • pull (separation k g i x t))
      (pick i (g.drive k y t) - H y^2 • pull (separation k g i y t)) := by
  obtain ⟨hd,hb,ha⟩ := hm.optic i
  have hu := floors hf hm i hx ht
  have hv := floors hf hm i hy ht
  have hj := ratio_res hf hm i hx hy ht
  dsimp only
  rw [Sheet.pick_drive,Sheet.pick_drive]
  exact force_sec (epsilon _ _) (abs_nonneg _) (edges i (soft hf.size hm.atq hx hy ht))
    (by simpa [optic] using narrow hf.size hd hx hy ht) hu.1 hv.1 hu.2 hv.2
    (clock_sec hf hm hx hy) (by simpa using narrow hf.size hb hx hy ht)
    (by simpa using narrow hf.size ha hx hy ht) (gap_sq hf hm i hx hy ht) hj.1 hj.2

lemma drive_sec (hf : g.Fence C r₀) (hm : Mild C g)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) :
    let k := C.size
    let H := timeValue k g.span
    let f := fun z => g.drive k z t - H z^2 • pulls (g.run k z t)
    ‖f x-f y‖ ≤ 10^16*(g.layout.error k:ℝ)*|x-y| := by
  exact join_bound (force_edge hf hm .ab hx hy ht).rise
    (force_edge hf hm .bc hx hy ht).rise (force_edge hf hm .ac hx hy ht).rise

end Ribbon.Sec

end Newton

end ThreeBody.Space
