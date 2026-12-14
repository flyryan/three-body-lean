module

public import ThreeBody.SpaceNewtonDecodeContinuous

/-! # Link a fixed chronological slot to a unique physical minimum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Ribbon.Recover
open Local
variable {p q : Coeff} {i₀ j₀ : Index} {η : ℝ}
variable {τ d₀ : Fin 7 → ℝ} {f f₀ : Index → ℚ}
variable {a₀ b₀ y₀ w₀ : ℚ} {m₀ : ℕ}

variable {C : Setup} {M₀ : Masses} {b₁ : Anchor} {ts : List Target}
  {ws : List Piece} {P₀ : ℝ → ℝ → Triple3} {V₀ : ℝ → Triple3}
  {g₀ : ℝ → ℝ} {p₁ : Pair} {l r : ℝ} {i : Index}

def output (i : Index) (p : Pair) (F : ℝ → Triple3) (t : ℝ) : ℝ :=
  if i.val % 2 = 0 then t else distance F p t

def selected (ts : List Target) (h : ts.length = 7) (i : Index) : Target :=
  ts.get ((row i).cast h.symm)

/-- A table bridge permits scaling the integer polynomials by a common
factor, independent of the precision of the witness. -/
def Bridge (R : ℕ) (ts : List Target) (h : ts.length = 7) : Prop :=
  ∀ (i : Index) (F : ℝ → Triple3) (x t : ℝ),
    (selected ts h i).Meets R F x t →
      (pickOutput i).encloses x (output i (selected ts h i).label F t)

def leftEnd (i : Index) : ℝ := sevenCuts (row i).val
def rightEnd (i : Index) : ℝ := sevenCuts ((row i).val + 1)

lemma range_ends (i : Index) : 0 ≤ leftEnd i ∧ rightEnd i ≤ 12 := by
  have h : ∀ j : Fin 7, 0 ≤ sevenCuts j.val ∧ sevenCuts (j.val+1) ≤ 12 := by decide +kernel
  simpa [leftEnd,rightEnd] using
    And.intro ((Rat.cast_le (K:=ℝ)).mpr (h (row i)).1) ((Rat.cast_le (K:=ℝ)).mpr (h (row i)).2)

lemma output_continuous (hc : ContinuousOn (fun y => stateOf (P₀ y) 0) (Icc (-1:ℝ) 1))
    (ha : ∀ y ∈ Icc (-1:ℝ) 1, Clear M (P₀ y) d 12)
    (hp : ∀ y ∈ Icc (-1:ℝ) 1, Pass (P₀ y) (leftEnd i) (rightEnd i) p₁ (g₀ y)) :
    ContinuousOn (fun y => output i p₁ (P₀ y) (g₀ y)) (Icc (-1:ℝ) 1) := by
  obtain ⟨hl,hr⟩ := range_ends i
  by_cases h : i.val % 2 = 0
  · simpa only [output,h,ite_true] using time_continuous hc ha hl hr hp
  simpa only [output,h,ite_false] using minimum_continuous hc ha hl hr hp

theorem slot (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)
    (H : MaximalFlight M Q V D F) (hx : |x| ≤ 1)
    (hq : ‖Q-b₁.point C.size x‖ ≤ (b₁.eq:ℝ)) (hv : ‖V-b₁.rate x‖ ≤ (b₁.ev:ℝ))
    (hs : accepts C b₁ ts 12 ws = true)
    (hw : divides C.size b₁.clock ts 12 (ws.map (band C.size)) sevenCuts = true)
    (ht : ts.length = 7) (hb : Bridge C.size ts ht) (i : Index) :
    let p := (selected ts ht i).label
    Icc 0 (12:ℝ) ⊆ D ∧ Clear M F C.away 12 ∧
    ∃ t, Pass F (leftEnd i) (rightEnd i) p t ∧
      (pickOutput i).encloses x (output i p F t) := by
  obtain ⟨hd,ha,τ,he⟩ := physical hl hn H hx hq hv hs
  have hu := windows hl hn H hx hq hv hs hw hd he
  have h := (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).1).1).2.1
  have hcl := clear_of_physical H (by simpa using (Rat.cast_lt (K:=ℝ)).mpr h : 0 < (C.away:ℝ)) hd (fun y hy => (ha y hy).1)
  push_cast at hd hcl
  let j := (row i).cast ht.symm
  have hp := hu.pass (j.cast (List.length_map (f:=report C.size)).symm)
  rw [from_map] at hp
  exact ⟨hd,hcl,τ j,hp,hb i F x _ (he.correct j)⟩

end Ribbon.Recover

end Newton

end ThreeBody.Space
