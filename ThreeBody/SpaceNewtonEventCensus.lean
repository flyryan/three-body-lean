module

public import ThreeBody.SpaceNewtonEventCount

/-! # The exact ordered list of all labelled minima below 3/5. -/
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

/-- The time records exhaust the original Newtonian flight on the
open interval. No derivative sign convention enters this statement. -/
structure Enumeration (F : ℝ → Triple3) (s e : ℝ) (ms : List Report)
    (τ : Fin ms.length → ℝ) : Prop where
  strict : StrictMono τ
  bounds : ∀ j, (ms.get j).Contains F (τ j)
  exact_iff : ∀ i t, (t ∈ Ioo s e ∧ Visit F i t) ↔
    ∃ j, (ms.get j).label = i ∧ τ j = t

theorem Census.enumerate (hc : Census F s z ms) :
    ∃ τ, Enumeration F s z ms τ := by
  have hacc := fun (j : Fin ms.length) => (hc.all _ (ms.get_mem j)).2.2
  unfold Report.Accurate at hacc
  choose τ hτ using hacc
  refine ⟨τ,?_,fun j => (hτ j).2.1,?_⟩
  · intro i j hij
    exact (hτ i).2.1.1.2.trans ((List.pairwise_iff_get.mp hc.sorted i j hij).trans
      (hτ j).2.1.1.1)
  intro i t
  constructor
  · rintro ⟨ht,hv⟩
    obtain ⟨m,hm,rfl,h⟩ := hc.complete t ⟨ht.1.le,ht.2⟩ i hv
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm
    exact ⟨j,rfl,((hτ j).2.2 t h.1 hv).symm⟩
  rintro ⟨j,rfl,rfl⟩
  obtain ⟨hl,hr,_⟩ := hc.all _ (ms.get_mem j)
  exact ⟨⟨hl.trans (hτ j).2.1.1.1,(hτ j).2.1.1.2.trans hr⟩,(hτ j).1⟩

theorem census (H : P₀.Flight h₀ D F)
    (hv : verify P₀ T γ eQ eV gs = some B₁) (hc : count (origin P₀) gs ms = true) :
    Census F 0 T ms := by
  have he := verified hv
  have hq := count_ok (laws_match _) H (at_origin H) he.ok hc
  rwa [he.time,show (origin P₀).time = 0 from rfl,Rat.cast_zero] at hq

theorem exact_count (H : P₀.Flight h₀ D F)
    (hv : verify P₀ T γ eQ eV gs = some B₁) (hc : count (origin P₀) gs ms = true) :
    ∃ τ, Enumeration F 0 T ms τ :=
  (census H hv hc).enumerate

end Newton

end ThreeBody.Space
