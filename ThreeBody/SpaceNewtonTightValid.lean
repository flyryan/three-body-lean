module

public import ThreeBody.SpaceNewtonTightBudget

/-! # Extract the checked real inequalities from one panel of rational data. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Tight
variable {i₀ i₁ j₀ j₁ q₀ q₁ q₂ q₃ q₄ C D₀ : ℝ}

open Local
variable {M₀ : Masses} {L : Law} {g : Panel} {δ ε γ eQ eV T : ℚ}
  {gs : List Panel} {ms : List Report} {B₀ B₁ : Box} {R : ℕ}
  {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Surface.Ports}

variable {a b c l r : ℝ}

structure Valid (L : Law) (δ : ℚ) (B₀ : Box) (g : Panel) : Prop where
  slack : 0 ≤ δ
  scale : 0 < g.scale
  span : 0 < g.span
  gap : 0 < g.gap
  dq : 0 ≤ g.dq
  dv : 0 ≤ g.dv
  clear : clearances g (squares g) = true
  fits : (price L δ B₀ g (squares g)).Fits g

theorem check_ok (hh : check L δ B₀ g = true) : Valid L δ B₀ g := by
  obtain ⟨a,b,c,d,e,f,h,i⟩ := of_decide_eq_true hh
  exact ⟨a,b,c,d,e,f,h,i⟩

lemma slope_eq (hl : L.Matches M₀) (g : Panel) (s : Vec) :
    (lipschitz L g s:ℝ) =
      (g.span:ℝ)^2 * growth M₀ (guard g s.1) (guard g s.2.1) (guard g s.2.2) := by
  simp only [lipschitz,growth,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_div,
    Rat.cast_add,Rat.cast_max,hl.1,hl.2.1,hl.2.2]

lemma discrepancy_le (hl : L.Matches M₀) (g : Panel) (δ : ℚ) :
    discrepancy L g.scale g.span g.gap g.pos (differentiate (differentiate g.pos)) g.poles +
      g.span^2*(2*δ/g.gap^2) ≤ error L δ g (squares g) := by
  have hn : 0 ≤ L.total := by
    apply Rat.cast_nonneg (K := ℝ) |>.mp
    rw [hl.sum]
    exact mul_nonneg M₀.grav.le M₀.total_pos.le
  change _ ≤ g.span^2 * (L.total * ((Swift.total g.scale g.pos g.poles:ℚ) /
    ((g.scale:ℚ)^8*g.gap^2))) +
    linearBound (clear (L.timeScale g.span)) g.scale (model g.pos g.poles)
      (differentiate (differentiate g.pos)) + _
  unfold discrepancy
  dsimp only
  refine add_le_add_left (add_le_add_left ?_ _) _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast Swift.total_le _ _ _) (by positivity))
    hn) (sq_nonneg _)

variable (hg : Valid L δ B₀ g)
include hg

lemma Valid.margin (hx : x ∈ Icc (0:ℝ) 1) :
    Apart (g.path x) ((g.gap:ℝ)+2*g.dq) := by
  have ha := distances hg.scale (hg.clear :
    pairChecks g.scale (g.gap+2*g.dq) g.pos g.poles = true) hx
  rwa [Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat] at ha

lemma Valid.residual (hl : L.Matches M₀) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(g.span:ℝ)^2 • M₀.accel (g.path x) - g.second x‖ +
    (g.span:ℝ)^2 * (2*δ/(g.gap:ℝ)^2) ≤ (error L δ g (squares g):ℝ) := by
  have h₁ : g.gap ≤ g.gap + 2*g.dq :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) hg.dq)
  have hc : pairChecks g.scale (g.gap+2*g.dq) g.pos g.poles = true := hg.clear
  have he := discrepancy_bound hl hg.scale hg.gap h₁ hc hx g.span
    (differentiate (differentiate g.pos))
  have hh := (Rat.cast_le (K := ℝ)).mpr (discrepancy_le hl g δ)
  push_cast at hh
  exact (add_le_add_left he _).trans hh

end Tight

end Newton

end ThreeBody.Space
