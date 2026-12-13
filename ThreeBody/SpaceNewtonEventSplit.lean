module

public import ThreeBody.SpaceNewtonEventEpisodes

/-! # Finite verification of separators for a variable horizon and arbitrary rational reports. -/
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

/-- The proposed cuts include zero and the terminal time.
No assumption on the spacing of the true events is supplied. -/
def splits (ms : List Report) (cuts : Fin (ms.length+1) → ℚ)
    (T : ℚ) (gs : List Panel) : Bool :=
  decide (cuts 0 = 0 ∧ cuts (Fin.last ms.length) = T ∧
    (∀ j, gate (cuts j) 0 gs = true) ∧
    ∀ i : Fin ms.length, cuts i.castSucc ≤ (ms.get i).left ∧ (ms.get i).right ≤ cuts i.succ)

variable {cuts : Fin (ms.length+1) → ℚ}

theorem windows (H : P₀.Flight h₀ D F) (hv : verify P₀ T γ eQ eV gs = some B₁)
    (he : Enumeration F 0 T ms τ) (hs : splits ms cuts T gs = true) :
    Windows F 0 T ms τ (fun j => (cuts j:ℝ)) := by
  obtain ⟨hf,hl,hg,hbox⟩ := of_decide_eq_true hs
  refine ⟨he,by simp [hf],by simp [hl],?_,fun j => verify_gate H hv (hg j),?_⟩
  · intro p t ht
    have hd := (verify_ok H hv).1 t (Icc_subset_uIcc ht)
    exact (flight_distance H hd.1 p).continuousWithinAt
  intro i
  have hc := (he.bounds i).1
  exact ⟨((Rat.cast_le (K := ℝ)).mpr (hbox i).1).trans_lt hc.1,
    hc.2.trans_le ((Rat.cast_le (K := ℝ)).mpr (hbox i).2)⟩

theorem connected_count (H : P₀.Flight h₀ D F)
    (hv : verify P₀ T γ eQ eV gs = some B₁) (hc : count (origin P₀) gs ms = true)
    (hs : splits ms cuts T gs = true) :
    ∃ τ, Episodes F 0 T ms τ := by
  obtain ⟨τ,he⟩ := exact_count H hv hc
  exact ⟨τ,(windows H hv he hs).episodes⟩

end Newton

end ThreeBody.Space
