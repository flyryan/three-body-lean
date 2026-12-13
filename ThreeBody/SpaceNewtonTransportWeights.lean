module

public import ThreeBody.SpaceNewtonTransportSlopes

/-! # Exact integer residual for the linearized equations with mass terms. -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Transport

variable {ι : Type} [Fintype ι] {K S m n₀ : ℕ}

open Local Search
variable {L : Law} {M₀ : Masses} {B₀ B₁ : Box} {g : Panel} {μ : E} {H : Square}
  {r δ ε γ eQ eV T : ℚ}
variable {b : Bundle} {ξ : Axis → ℝ} {η : ℚ}
variable {U W Z : Vec} {p q : Coeff} {l l' : Lines} {R : ℕ} {c : Column}

def factorLaw (u : Search.Point) : Law := ⟨u 0,u 1,u 2⟩

def paramWeights (h : ℚ) (u : Search.Point) := clear ((factorLaw u).timeScale h)

lemma paramWeights_ok (h : ℚ) (u : Search.Point) (l : Lines) (x : ℝ) :
    lines (weighted (paramWeights h u) l) x =
      (((paramWeights h u).den:ℝ)*(h:ℝ)^2) • load (point u) (lines l x) := by
  have hw := clear_eq ((factorLaw u).timeScale h)
  simp only [Law.timeScale,factorLaw,Rat.cast_mul,Rat.cast_pow] at hw
  simp only [lines,weighted,intV_eq,addV_eq,subV_eq,Int.cast_neg,paramWeights,Law.timeScale,factorLaw,
    hw.1,hw.2.1,hw.2.2,load,point]
  apply Prod.ext
  · simp only [Prod.smul_fst]
    module
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd] <;> module

def blend (k j : ℕ) (p q : Lines) : Lines :=
  (addV (intV k p.1) (intV j q.1), addV (intV k p.2.1) (intV j q.2.1),
   addV (intV k p.2.2) (intV j q.2.2))

lemma blend_eval (k j : ℕ) (p q : Lines) (x : ℝ) :
    lines (blend k j p q) x = (k:ℝ) • lines p x + (j:ℝ) • lines q x := by
  simp only [lines,blend,addV_eq,intV_eq,Int.cast_natCast]
  rfl

def combined (J W : Whole) (R : ℕ) (e a q : Lines) :=
  blend W.den J.den (linearZ J R e a) (weighted W q)

def bill (J W : Whole) (R : ℕ) (e a q : Lines) : ℚ :=
  (radius (combined J W R e a q):ℚ) / ((W.den:ℚ)*J.den*(R:ℚ)^2)

variable {J : Whole} {u₀ : Search.Point}

lemma combined_eq (hr : 0 < R) (hj : J.Matches M r)
    (e a q : Lines) (u₀ : Search.Point) (x : ℝ) :
    (((paramWeights r u₀).den:ℝ)*J.den*(R:ℝ)^2) •
      ((r:ℝ)^2 • (gravity M (scaled R e x) + load (point u₀) (scaled R q x)) -
        curve R a x) =
    lines (combined J (paramWeights r u₀) R e a q) x := by
  rw [combined,blend_eval,←linearZ_scaled hj hr,paramWeights_ok,scaled,scaled,load_smul]
  have hp : 0 < (R:ℝ) := by exact_mod_cast hr
  rw [smul_add,add_sub_right_comm,smul_add,smul_smul,
    smul_smul,smul_smul,smul_smul]
  congr 2 <;> field_simp

theorem bill_bound (hr : 0 < R) (hj : J.Matches M r)
    (e a q : Lines) (u₀ : Search.Point) (hx : x ∈ Icc (0:ℝ) 1) :
    ‖(r:ℝ)^2 • (gravity M (scaled R e x) + load (point u₀) (scaled R q x)) -
        curve R a x‖ ≤ (bill J (paramWeights r u₀) R e a q:ℝ) := by
  have h₁ : 0 < (R:ℝ) := by exact_mod_cast hr
  have h₂ : 0 < (J.den:ℝ) := by exact_mod_cast hj.1
  have h₃ : 0 < ((paramWeights r u₀).den:ℝ) := by
    exact_mod_cast clear_positive ((factorLaw u₀).timeScale r)
  simp only [bill,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
  rw [le_div_iff₀ (by positivity),mul_comm,←Real.norm_of_nonneg
    (show 0 ≤ ((paramWeights r u₀).den:ℝ)*J.den*(R:ℝ)^2 by positivity),
    ←norm_smul,combined_eq hr hj]
  exact lines_bound _ hx

end Transport

end Newton

end ThreeBody.Space
