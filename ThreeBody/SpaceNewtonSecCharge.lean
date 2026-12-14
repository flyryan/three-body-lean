module

public import ThreeBody.SpaceNewtonSecShift

/-! # The secant driving term for a comparison centered on the same family of fitted orbits. -/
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

def forcing (C : Setup) (g : Sheet) (r : Bill) : ℚ :=
  10^20 * g.layout.error C.size + 10^8 * C.perturb + 1538 * g.growth C * r.dq

noncomputable def forceAt (M : Masses) (g : Sheet) (R : ℕ) (x t : ℝ) (P : Triple3) :=
  timeValue R g.span x ^ 2 • M.accel P - g.bend R x t

lemma force_split (M M₀ : Masses) (g : Sheet) (R : ℕ) (x t : ℝ) (P : Triple3) :
    forceAt M g R x t P =
      res M₀ g R x t + timeValue R g.span x ^ 2 • (M.accel P - M₀.accel P) +
      timeValue R g.span x ^ 2 • inc M₀ (g.run R x t) (P-g.run R x t) := by
  unfold forceAt res inc
  rw [add_sub_cancel,smul_sub,smul_sub]
  abel

lemma variation_cost (hf : g.Fence C r₁.dq) (hm : Mild C g) (hl : C.model.Matches M₀)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1) (hA : ‖A‖ ≤ (r₁.dq:ℝ)) (hB : ‖B‖ ≤ (r₁.dq:ℝ)) :
    let R := C.size
    let H := timeValue R g.span
    ‖H x^2 • inc M₀ (g.run R x t) A - H y^2 • inc M₀ (g.run R y t) B‖ ≤
      (g.growth C:ℝ) * ‖A-B‖ + 1538*(g.growth C:ℝ)*r₁.dq*|x-y| := by
  have h (i : Pair) := hf.guard i
  simp only [hm.away,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h
  have ht₀ := ((hf.clock hx).1.trans (hf.clock hx).2)
  have hh := delta_h hf hm hx hy
  rw [Sheet.growth_eq hl]
  exact shift M₀ (h .ab) (h .bc) (h .ac) (hf.guards hx ht) (hf.guards hy ht)
    hA hB (soft hf.size hm.atq hx hy ht).rise (hh.weaken (abs_nonneg _) le_rfl ht₀)

theorem charge_ok (hf : g.Fence C r₁.dq) (hm : Mild C g)
    (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ht : |t| ≤ 1)
    (hp : ‖P-g.run C.size x t‖ ≤ (r₁.dq:ℝ))
    (hq : ‖Q-g.run C.size y t‖ ≤ (r₁.dq:ℝ))
    (h : ‖(P-g.run C.size x t)-(Q-g.run C.size y t)‖ ≤ |x-y|) :
    ‖forceAt M g C.size x t P - forceAt M g C.size y t Q‖ ≤
      (forcing C g r₁:ℝ)*|x-y| + (g.growth C:ℝ)*‖(P-g.run C.size x t)-(Q-g.run C.size y t)‖ := by
  have h₁ := defect hf hm hl hx hy ht
  have h₂ := hf.apart hx ht hp
  have h₃ := hf.apart hy ht hq
  simp only [hm.away,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h₂ h₃
  have h₄ : ‖P-Q‖ ≤ 2*|x-y| := by
    have hv : ‖g.run C.size x t-g.run C.size y t‖ ≤ 1/2*|x-y| := (soft hf.size hm.atq hx hy ht).rise
    have hsum := norm_add_le ((P-g.run C.size x t)-(Q-g.run C.size y t))
      (g.run C.size x t-g.run C.size y t)
    rw [sub_sub_sub_comm,sub_add_cancel] at hsum
    rw [sub_sub_sub_comm] at h
    linarith only [h,hv,hsum,abs_nonneg (x-y)]
  have h₅ := change_sec hn hl h₂ h₃ h₄ (clock_sec hf hm hx hy)
  have h₆ := variation_cost hf hm hl hx hy ht hp hq
  rw [force_split M M₀,force_split M M₀,add_sub_add_comm,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₁ h₅)) h₆).trans_eq ?_)
  unfold forcing
  push_cast
  ring

end Ribbon.Sec

end Newton

end ThreeBody.Space
