module

public import ThreeBody.SpaceNewtonTightGuards

/-! # A single rational test for the two error budgets in a panel. -/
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

/-- A second-order propagation test in normalized panel time.
All inputs have exact rational arithmetic. -/
structure Price where
  slope : ℚ
  error : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ

def Price.Fits (p : Price) (g : Panel) : Prop :=
  0 ≤ p.slope ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 0 ≤ p.e ∧
  p.error+p.slope*p.a ≤ p.c ∧ p.slope*p.b ≤ p.d ∧
  p.slope*(p.c+p.d/3+p.e/12) ≤ p.e ∧
  p.a+p.b+p.c/2+p.d/6+p.e/24 ≤ g.dq ∧
  p.b+p.c+p.d/2+p.e/6 ≤ |g.span| * g.dv ∧
  p.error+p.slope*g.dq ≤ |g.span| * g.dv

instance (p : Price) (g : Panel) : Decidable (p.Fits g) := by
  unfold Price.Fits
  infer_instance

def lipschitz (L : Law) (g : Panel) (s : Vec) : ℚ :=
  let a := guard g s.1
  let b := guard g s.2.1
  let c := guard g s.2.2
  g.span^2 * max (4*(L.b/a^3+L.c/c^3))
    (max (4*(L.c/b^3+L.a/a^3)) (4*(L.a/c^3+L.b/b^3)))

def error (L : Law) (δ : ℚ) (g : Panel) (s : Vec) : ℚ :=
  let j := clear (L.timeScale g.span)
  let bill := max (Swift.cap g.scale s.1 g.poles.1)
    (max (Swift.cap g.scale s.2.1 g.poles.2.1) (Swift.cap g.scale s.2.2 g.poles.2.2))
  let bound := (bill:ℚ) / ((g.scale:ℚ)^8 * g.gap^2)
  g.span^2 * (L.total * bound) +
    linearBound j g.scale (model g.pos g.poles) (differentiate (differentiate g.pos)) +
    g.span^2 * (2*δ/g.gap^2)

def price (L : Law) (δ : ℚ) (B₀ : Box) (g : Panel) (s : Vec) : Price :=
  let C := lipschitz L g s
  let J := error L δ g s
  let a := g.qStart B₀ + 1/g.scale
  let b := g.vStart B₀
  let c := J + C*a
  let d := C*b
  let e := C*(12*c+4*d)/(12-C)
  ⟨C,J,a,b,c,d,e⟩

def check (L : Law) (δ : ℚ) (B₀ : Box) (g : Panel) : Bool :=
  let s := squares g
  decide (0 ≤ δ ∧ 0 < g.scale ∧ 0 < g.span ∧ 0 < g.gap ∧ 0 ≤ g.dq ∧ 0 ≤ g.dv ∧
    clearances g s = true ∧ (price L δ B₀ g s).Fits g)

variable {p : Price}

structure Budget (p : Price) (g : Panel) : Prop where
  limit : Barrier p.a p.b p.c p.d p.e p.slope p.error
  pos : height p.a p.b p.c p.d p.e 1 ≤ (g.dq:ℝ)
  vel : pace p.b p.c p.d p.e 1 ≤ |(g.span:ℝ)| * g.dv
  acc : (p.error:ℝ) + p.slope*g.dq ≤ |(g.span:ℝ)| * g.dv

theorem Price.Fits.budget (h : p.Fits g) : Budget p g := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := h
  have ha := (Rat.cast_le (K := ℝ)).mpr h₈
  have hb := (Rat.cast_le (K := ℝ)).mpr h₉
  have hc := (Rat.cast_le (K := ℝ)).mpr h₁₀
  push_cast at ha hb hc
  refine ⟨⟨by exact_mod_cast h₂,by exact_mod_cast h₃,by exact_mod_cast h₄,by exact_mod_cast h₅,
    by exact_mod_cast h₁,by exact_mod_cast h₆,by exact_mod_cast h₇,ha⟩,?_,?_,by exact_mod_cast h₁₁⟩
  · simpa only [height,one_pow,mul_one] using hb
  simpa only [pace,one_pow,mul_one] using hc

end Tight

end Newton

end ThreeBody.Space
