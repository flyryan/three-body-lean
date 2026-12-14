module

public import ThreeBody.SpaceNewtonSecSlots
public import ThreeBody.SpaceNewtonDecodeNoise

/-! # A signed monotone readout for every pair of sensors. -/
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

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

variable {η T : ℚ} {ws : List Piece} {w₀ : Piece}
  {s₀ s₁ : State} {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
  {τ σ τ' σ' : Fin ts.length → ℝ}

variable {Q' V' : Triple3} {D' : Set ℝ}

open Recover
variable {h₇ : ts.length = 7} {a₀ a₁ : Index → ℝ} {i₁ i₂ : Index}

/-- The signed linear combination at the actual readings. Integer weights
annihilate the quadratic term of the prediction. -/
def orient (i j : Index) (a : Index → ℝ) : ℝ :=
  (sign (linear (combo i j)):ℝ) * ((quad j:ℝ)*a i-(quad i:ℝ)*a j) * Seven.base

lemma center_eval (i : Index) (x : ℝ) :
    (pickOutput i).center x * Seven.base = ev (coefficients i) x := by
  rw [Seven.Output.center,div_mul_cancel₀ _ Seven.base_pos.ne',coefficients,ev,Recover.link]

lemma orient_center (i j : Index) (x : ℝ) :
    orient i j (fun k => (pickOutput k).center x) =
    (sign (linear (combo i j)):ℝ) * ev (combo i j) x := by
  rw [orient,mul_assoc,sub_mul,mul_assoc,mul_assoc (quad i:ℝ),center_eval,center_eval]
  unfold combo
  rw [minus_ev,times_ev,times_ev]

lemma oriented_diff (i j : Index) (a b : Index → ℝ) (k : ℝ)
    (hi : |a i-b i| ≤ k) (hj : |a j-b j| ≤ k) :
    |orient i j a - orient i j b| ≤ (multiplier i j:ℝ)*k := by
  unfold orient
  rw [←sub_mul,←mul_sub,sub_sub_sub_comm,←mul_sub,←mul_sub,abs_mul,abs_mul,sign_abs,one_mul,
    abs_of_pos Seven.base_pos,multiplier,Int.cast_mul,Int.cast_add,Int.cast_abs,Int.cast_abs,
    mul_right_comm _ (Seven.base:ℝ),add_mul]
  apply mul_le_mul_of_nonneg_right _ Seven.base_pos.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hi (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hj (abs_nonneg _))

lemma weight_ok (hij : i₁ ≠ i₂) :
    (multiplier i₁ i₂:ℝ) ≤ 37506000*(gain (combo i₁ i₂):ℝ) := by
  exact_mod_cast (all_pairs i₁ i₂ hij).2.2

lemma Controls.orient_error (h : Controls η x y a₀ a₁) (i j : Index) :
    |(orient i j a₁ - orient i j a₀) -
      (sign (linear (combo i j)):ℝ)*(ev (combo i j) y-ev (combo i j) x)| ≤
      (multiplier i j:ℝ) * ((η:ℝ)*|x-y|) := by
  have hh := oriented_diff i j (fun k => a₀ k - (pickOutput k).center x)
    (fun k => a₁ k - (pickOutput k).center y) _ (h i) (h j)
  rw [mul_sub,←orient_center,←orient_center]
  convert hh using 1
  rw [abs_sub_comm]
  congr 1
  unfold orient
  ring

theorem Controls.directed (h : Controls η x y a₀ a₁) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hη : η ≤ 1/10^12) (hxy : x ≤ y) (hij : i₁ ≠ i₂) :
    (gain (combo i₁ i₂):ℝ) * (99996/100000 * (y-x)) ≤ orient i₁ i₂ a₁ - orient i₁ i₂ a₀ := by
  have hp : 0 < (gain (combo i₁ i₂):ℝ) := by exact_mod_cast (all_pairs i₁ i₂ hij).1
  have hh := (abs_le.mp (h.orient_error i₁ i₂)).1
  have hw := Recover.secant (combo i₁ i₂) hx hy hxy
  have hd := (Rat.cast_le (K:=ℝ)).mpr hη
  push_cast at hd
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hxy)] at hh
  have hm : 0 ≤ (multiplier i₁ i₂:ℝ) := by
    simp only [multiplier,Int.cast_mul,Int.cast_add,Int.cast_abs]
    exact mul_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) Seven.base_pos.le
  have ha := mul_le_mul_of_nonneg_left hd hm
  have hb := weight_ok hij
  have hc : (multiplier i₁ i₂:ℝ)*η ≤ (gain (combo i₁ i₂):ℝ)*4/100000 := by
    linarith only [hp,ha,hb]
  linarith only [hh,hw,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy)]

end Ribbon.Sec

end Newton

end ThreeBody.Space
