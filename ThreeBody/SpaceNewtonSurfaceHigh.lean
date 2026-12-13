module

public import ThreeBody.SpaceNewtonSurfaceCross

/-! # Strict polynomial tests for distances above or below the threshold. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

variable {i₀ : Pair} {s₁ s₂ s₃ a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} {U V₀ A₀ : ℝ → E} {W : ℝ → ℝ}

variable {g : Panel} {B₀ B₁ : Box} {L : Law} {p : Pair} {r : ℚ}

open Local
variable {b : Track} {f : Coeff} {lo hi : ℚ}

variable {m : Report} {ms : List Report} {gs : List Panel}

open Enclosures (Problem)
variable {P₀ : Problem} {h₀ : P₀.Valid} {T γ eQ eV : ℚ}

variable {a : Fin (ms.length+1) → ℝ} {τ : Fin ms.length → ℝ}

namespace Surface

variable {q : Pair} {e y₀ y₁ y₂ y₃ u₁ u₂ : ℝ}

def high (b : Track) :=
  decide ((3/5+b.dq)^2 < floorZ b (squareZ b.q))

def low (b : Track) :=
  decide (b.dq < 3/5 ∧ (cost (squareZ b.q):ℚ) / b.scale^2 < (3/5-b.dq)^2)

def transverse (b : Track) : Bool := high b || low b || signed b

variable (hc : Tracking b U V₀ A₀)

lemma norm_sq_at (b : Track) (x : ℝ) :
    ev (squareZ b.q) x / (b.scale:ℝ)^2 = ‖fitted b.scale b.q x‖^2 := by
  rw [squareZ, fitted_inner, real_inner_self_eq_norm_sq]

include hc
lemma over (hx : x ∈ Icc (0:ℝ) 1)
    (hh : (3/5+(b.dq:ℝ))^2 < ‖fitted b.scale b.q x‖^2) : 3/5 < ‖U x‖ := by
  have hp := hc.pos x hx
  have hn := (norm_nonneg _).trans hp
  have ht := (sq_lt_sq₀ (by positivity) (norm_nonneg _)).mp hh
  linarith only [ht,(abs_le.mp ((abs_norm_sub_norm_le _ _).trans hp)).1]

lemma under (hx : x ∈ Icc (0:ℝ) 1) (hd : (b.dq:ℝ) < 3/5)
    (hh : ‖fitted b.scale b.q x‖^2 < (3/5-(b.dq:ℝ))^2) : ‖U x‖ < 3/5 := by
  have hp := hc.pos x hx
  have ht := (sq_lt_sq₀ (norm_nonneg _) (sub_nonneg.mpr hd.le)).mp hh
  linarith only [ht,(abs_le.mp ((abs_norm_sub_norm_le _ _).trans hp)).2]

lemma above (hx : x ∈ Icc (0:ℝ) 1) (he : high b = true) : 3/5 < ‖U x‖ := by
  have hh := (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true he)
  push_cast at hh
  exact over hc hx (hh.trans_le ((floorZ_ok _ _ hx).trans_eq (norm_sq_at _ _)))

lemma below (hx : x ∈ Icc (0:ℝ) 1) (he : low b = true) : ‖U x‖ < 3/5 := by
  obtain ⟨hd,hh⟩ := of_decide_eq_true he
  have hh' := (Rat.cast_lt (K := ℝ)).mpr hh
  have hd' := (Rat.cast_lt (K := ℝ)).mpr hd
  push_cast at hh' hd'
  apply under hc hx hd'
  rw [←norm_sq_at]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    ((le_abs_self _).trans (ev_bound _ hx)) (sq_nonneg _)) hh'

theorem nonzero (hx : x ∈ Icc (0:ℝ) 1) (he : transverse b = true)
    (hd : ‖U x‖ = 3/5) : radialPair U V₀ x ≠ 0 := by
  simp only [transverse,Bool.or_eq_true] at he
  rcases he with (h|h)|h
  · exact ((above hc hx h).ne' hd).elim
  · exact ((below hc hx h).ne hd).elim
  exact hc.nonzero h hx

end Surface

end Newton

end ThreeBody.Space
