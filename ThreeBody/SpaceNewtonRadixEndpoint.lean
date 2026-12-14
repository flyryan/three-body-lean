module

public import ThreeBody.SpaceNewtonRadixResponse

/-! # Exact position and speed at joins in physical time. -/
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

lemma point_eq (R : ℕ) (c : ℚ) (u : Bodies ℤ) :
    point (readPoint R c u) =
      (c:ℝ)⁻¹ • (R:ℝ)⁻¹ • toVec (fun n : ℤ => (n:ℝ)) u := by
  ext i
  fin_cases i <;> simp [point,readPoint,toVec]

lemma read_eq (R : ℕ) (c : ℚ) (p : Points) :
    realize (readAll R c p) = (c:ℝ)⁻¹ • (R:ℝ)⁻¹ • atZ p := by
  simp only [readAll,realize,map3,point_eq]
  rfl

variable (hg : Paid L γ a₀ g)
include hg

lemma Paid.base_eq : realize g.base = g.path 0 := by
  rw [base,read_eq,Rat.cast_one,inv_one,one_smul,path,path9,initial9 hg.spec]

lemma Paid.speed_eq : realize g.speed = (g.span:ℝ)⁻¹ • g.speedPath 0 := by
  rw [speed,read_eq,speedPath,path9,initial9 hg.once]

lemma Paid.end_q : realize (g.after a₀).q = g.path 1 := by
  rw [after]
  dsimp only
  rw [read_eq,Rat.cast_one,inv_one,one_smul,path,path9,hg.body.final9 hg.spec]

lemma Paid.end_v : realize (g.after a₀).v = (g.span:ℝ)⁻¹ • g.speedPath 1 := by
  rw [after]
  dsimp only
  rw [read_eq,speedPath,path9,hg.clean_v.final9 hg.once]

lemma Paid.position_in (hb : Holds a₀ F) :
    ‖F a₀.time - g.path 0‖ < ((g.price L γ a₀).a:ℝ) := by
  have he : ‖F a₀.time - g.path 0‖ ≤ (g.qStart a₀:ℝ) := by
    rw [qStart,Rat.cast_add,←hg.base_eq]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb.1 (delta_ok _ _))
  change _ < ((g.qStart a₀ + 1/g.scale:ℚ):ℝ)
  rw [Rat.cast_add]
  have hs := hg.scale_pos
  exact lt_of_le_of_lt he (lt_add_of_pos_right _ (Rat.cast_pos.mpr (by positivity)))

lemma Paid.velocity_in (hb : Holds a₀ F) :
    ‖(g.span:ℝ) • deriv F a₀.time - g.speedPath 0‖ ≤ ((g.price L γ a₀).b:ℝ) := by
  have ht : 0 < (g.span:ℝ) := Rat.cast_pos.mpr hg.span_pos
  have ha := delta_ok a₀.v g.speed
  rw [hg.speed_eq] at ha
  have hh := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hb.2 ha)
  have he := mul_le_mul_of_nonneg_left hh (norm_nonneg (g.span:ℝ))
  rw [←norm_smul,smul_sub,smul_inv_smul₀ ht.ne',Real.norm_of_nonneg ht.le] at he
  change _ ≤ (g.vStart a₀:ℝ)
  rwa [vStart,Rat.cast_mul,Rat.cast_add]

end Tile

end Radix

end Newton

end ThreeBody.Space
