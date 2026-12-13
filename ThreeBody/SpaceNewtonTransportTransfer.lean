module

public import ThreeBody.SpaceNewtonTransportColumn

/-! # A verified response error on one panel transports the full correlated enclosure. -/
@[expose] public section
noncomputable section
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

def response (b : Bundle) (ξ : Axis → ℝ) (x : ℝ) : Triple3 :=
  ∑ j, ξ j • curve b.g.scale (b.col j).pos x

def responseD (b : Bundle) (ξ : Axis → ℝ) (x : ℝ) : Triple3 :=
  ∑ j, ξ j • curve b.g.scale (differentiate (b.col j).pos) x

def responseDD (b : Bundle) (ξ : Axis → ℝ) (x : ℝ) : Triple3 :=
  ∑ j, ξ j • curve b.g.scale (differentiate (differentiate (b.col j).pos)) x

lemma rescale_response (b : Bundle) (ξ : Axis → ℝ) (x : ℝ) :
    (b.g.span:ℝ)⁻¹ • responseD b ξ x =
    ∑ j, ξ j • (b.g.span:ℝ)⁻¹ • curve b.g.scale (differentiate (b.col j).pos) x := by
  rw [responseD,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem Starts.recovers (h : Starts b) (Q V : Triple3) (μ : E) :
    response b (flat Q V μ) 0 = Q ∧
    (b.g.span:ℝ)⁻¹ • responseD b (flat Q V μ) 0 = V ∧
    (∑ j, flat Q V μ j • point (direction j)) = μ := by
  rw [rescale_response]
  exact assemble h.eq Q V μ

theorem Ends.action (h : Ends b H) (ξ : Axis → ℝ) (i : Axis) :
    act (read H) (divisor b.g) ξ i =
      flat (response b ξ 1) ((b.g.span:ℝ)⁻¹ • responseD b ξ 1)
        (∑ j, ξ j • point (direction j)) i := by
  rw [response,rescale_response,combine,act,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm,mul_div_assoc,h.eq]

def Leftover (b : Bundle) (ξ : Axis → ℝ) (q v : Triple3) (ε η : ℚ) : Prop :=
  ‖q - response b ξ 1‖ ≤ (ε:ℝ) ∧
  ‖v - (b.g.span:ℝ)⁻¹ • responseD b ξ 1‖ ≤ (η:ℝ)

theorem Leftover.next {G : Square} (hk : 0 < K) (h₀ : Starts b) (h₁ : Ends b H)
    (hx : Supported K S m (read G) (flat Q V μ))
    (hf : Leftover b (flat Q V μ) P B ε η) :
    Supported K S (m+1) (read (advance K S H G (divisor b.g) (bounds ε η 0)))
      (flat P B μ) := by
  rw [advance_eq]
  apply Supported.next hk h₁.1 hx
  intro i
  rw [h₁.action,(h₀.recovers Q V μ).2.2,←flat_sub]
  exact components hf.1 hf.2 (fun j => by simp) i

end Transport

end Newton

end ThreeBody.Space
