module

public import ThreeBody.SpaceNewtonSurfacePhysical

/-! # Linear-work sufficient tests for panels well away from the threshold. -/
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

variable {cuts : Fin (ms.length+1) → ℚ} {ws : Fin ms.length → Ports}
  {σ₀ σ₁ : State} {k₀ : Query}

variable {arr dep : Fin ms.length → ℝ}

def squareCost (z : Vec) : ℕ := (cost z.1)^2 + (cost z.2.1)^2 + (cost z.2.2)^2

def initial (z : Vec) : ℤ :=
  (z.1.headD 0)^2 + (z.2.1.headD 0)^2 + (z.2.2.headD 0)^2

def cheap (n : ℕ) (d : ℚ) (z : Vec) :=
  let c := squareCost z
  decide ((3/5+d)^2 < ((2*initial z-c:ℤ):ℚ)/n^2 ∨
    d < 3/5 ∧ (c:ℚ)/n^2 < (3/5-d)^2)

lemma squareCost_ok (z : Vec) : cost (squareZ z) ≤ squareCost z := by
  unfold squareZ innerZ squareCost
  simp only [mulZ_eq,pow_two]
  exact (cost_plus _ _).trans (Nat.add_le_add
    ((cost_plus _ _).trans (Nat.add_le_add (cost_mul _ _) (cost_mul _ _))) (cost_mul _ _))

lemma initial_ok (z : Vec) : (squareZ z).headD 0 = initial z := by
  have hs := Swift.eval_head (squareZ z) 0
  have hx (c : Coeff) : ev c 0 = (c.headD 0:ℝ) := by simpa using Swift.eval_head c 0
  simp only [squareZ,innerZ,plus_ev,mulZ_ev,hx z.1,hx z.2.1,hx z.2.2,
    zero_mul,add_zero] at hs
  unfold initial
  simp only [pow_two]
  exact_mod_cast hs.symm

lemma head_low (z : Vec) :
    2*initial z-squareCost z ≤ Newton.low (squareZ z) := by
  rw [←initial_ok]
  have h := squareCost_ok z
  generalize squareZ z = f at *
  cases f with
  | nil => simpa [Newton.low] using h
  | cons a l =>
    simp only [Newton.low,List.headD_cons,List.tail_cons,cost] at *
    omega

theorem cheap_ok (hc : cheap b.scale b.dq b.q = true) : transverse b = true := by
  simp only [transverse,high,low,Bool.or_eq_true,decide_eq_true_eq]
  rcases of_decide_eq_true hc with h|⟨h,h'⟩
  · left; left
    exact h.trans_le (div_le_div_of_nonneg_right
      (by exact_mod_cast head_low b.q) (sq_nonneg _))
  left; right
  exact ⟨h,lt_of_le_of_lt (div_le_div_of_nonneg_right
    (by exact_mod_cast squareCost_ok b.q) (sq_nonneg _)) h'⟩

def quick (g : Panel) :=
  decide (3/5 < g.gap) || allPairs (fun p =>
    cheap g.scale (2*g.dq) (pick p (directed g.pos)) || transverse (track g p))

lemma quick_ok (he : quick g = true) : robust g = true := by
  simp only [quick,robust,allPairs,Bool.or_eq_true,Bool.and_eq_true] at *
  have hh (p : Pair) (hu : cheap g.scale (2*g.dq) (pick p (directed g.pos)) = true ∨
      transverse (track g p) = true) := hu.elim (fun h => cheap_ok (b := track g p) h) id
  exact he.imp_right (fun h => ⟨⟨hh _ h.1.1,hh _ h.1.2⟩,hh _ h.2⟩)

end Surface

end Newton

end ThreeBody.Space
