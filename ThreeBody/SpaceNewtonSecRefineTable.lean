module

public import ThreeBody.SpaceNewtonSecForward

/-! # Bisection against the polynomial centers alone, at a variable depth. -/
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

variable (hg : Paid C b₁ g r₁) (hc : Checked C m b₁ g r₁) (hl : C.model.Matches M₀)
  (hn : Tight.Nearby C.model C.perturb M) (HF : Dynamics M F) (HG : Dynamics M G)
  (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hb : Together C.size m b₁ x y F G)

open Recover

namespace Refine
variable {N b₀' : ℕ} {f₀ f' : Index → ℚ} {a₀ a₁ : Index → ℝ}
  {i₁ i₂ : Index} {p₁ q₁ : ℚ} {η₀ δ₀ : ℝ}
  {τ₀ d₀ : Fin 7 → ℝ} {s₀ : Finset Index}

def twoN (n : ℕ) (f : Index → ℚ) (i j : Index) : ℚ :=
  if i = j then 2
  else 2 * (locate (combo i j) (observed i j (f i) (f j)) n).1

def robust (n : ℕ) (f : Index → ℚ) : ℚ :=
  select (fun i => select (twoN n f i))

noncomputable def centers (x : ℝ) (i : Index) := (pickOutput i).center x

lemma obs_err (hi : |(f₀ i₁:ℝ) - centers x i₁| ≤ d)
    (hj : |(f₀ i₂:ℝ) - centers x i₂| ≤ d) :
    |(observed i₁ i₂ (f₀ i₁) (f₀ i₂):ℝ) - ev (combo i₁ i₂) x| ≤
      (multiplier i₁ i₂:ℝ)*d := by
  have he := oriented_diff i₁ i₂ (fun i => (f₀ i:ℝ)) (centers x) d hi hj
  unfold centers at he
  rw [orient_center,orient,mul_assoc,←mul_sub,abs_mul,sign_abs,one_mul] at he
  simpa only [observed,Rat.cast_mul,Rat.cast_sub,Rat.cast_intCast] using he

lemma estimate (N : ℕ) (hij : i₁ ≠ i₂) (hx : |x| ≤ 1)
    (hi : |(f₀ i₁:ℝ) - centers x i₁| ≤ d) (hj : |(f₀ i₂:ℝ) - centers x i₂| ≤ d) :
    |(twoN N f₀ i₁ i₂:ℝ) - 2*x| ≤ 2/2^N + 75012000*d := by
  have hd := (abs_nonneg _).trans hi
  have hp : 0 < (gain (combo i₁ i₂):ℝ) := by exact_mod_cast (all_pairs i₁ i₂ hij).1
  have hh := (obs_err hi hj).trans (mul_le_mul_of_nonneg_right (weight_ok hij) hd)
  rw [mul_comm (37506000:ℝ),mul_assoc] at hh
  obtain ⟨h₁,h₂⟩ := locate_ok hx (by positivity : 0 ≤ 37506000*d) hp hh N
  have hb := h₁.error
  rw [h₂] at hb
  rw [twoN,ite_eq_right hij,Rat.cast_mul,Rat.cast_ofNat,←mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [div_eq_mul_inv] at hb ⊢
  linarith only [hb]

end Refine

end Ribbon.Sec

end Newton

end ThreeBody.Space
