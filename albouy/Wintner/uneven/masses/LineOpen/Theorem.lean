module

public import LineOpen.Motion

@[expose] public section
noncomputable section
namespace LineOpen
open RealPatch Four LineGuard Set Filter Topology
open scoped Matrix Classical
variable {α : Type} {W : Window α}

open Tilt Beam Horizon MvPolynomial

/-- The exception set uses only the three mass ratios, in the input order.
No information about the direction of the velocity line, the three gaps,
gravity or positions enters the choice of polynomial. -/
def Restriction (m : Vec ℝ) :=
  ∀ {G : ℝ} {I : Set ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ},
    0<G → (∀ i,0<m i) → IsOpen I → IsPreconnected I →
    (∀ t ∈ I,Apart (q t)) →
    (∀ t∈I,HasDerivAt q (v t) t) →
    (∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t) →
    (∀ᶠ t in atTop,t∈I) → Apart u →
    Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u) →
    (∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0) →
    (∃ e : V ℝ,e≠0 ∧ ∀ i j,∃ r : ℝ,u i-u j=r • e) →
    ∃ n : V ℝ, n ≠ 0 ∧ ∀ t∈I, ∀ i j, (q t i-q t j) ⬝ᵥ n=0

theorem restriction : ∃ P : Equation, P≠0 ∧ ∀ m, aeval (ratios m) P ≠ 0 → Restriction m := by
  obtain ⟨P,n,f⟩:=avoid
  refine ⟨P,n,?_⟩
  intro m e G I q v u g p op conn h dq dv late distinct limit flat line
  have s : Separate (fun i=>G*m i) I q v u :=
    ⟨Four.newton g p op conn h dq dv,late,distinct,limit⟩
  exact ((f m p e).scale g.ne').fixed s line flat

/-- Uniform algebraic obstruction to changing planes at four distinct
collinear escape velocities, with no restrictions on the velocity gaps. -/
theorem polynomial :
    ∃ P : MvPolynomial (Fin 3) ℚ, P≠0 ∧
    ∀ {m : Label→ℝ} {G : ℝ} {I : Set ℝ} {q v : ℝ→Row Label ℝ} {u : Row Label ℝ}
    (_ : aeval ![m 1/m 0,m 2/m 0,m 3/m 0] P≠0)
    (_ : 0<G) (_ : ∀ i, 0<m i)
    (_ : IsOpen I) (_ : IsPreconnected I) (_ : ∀ t ∈ I,Apart (q t))
    (_ : ∀ t∈I,HasDerivAt q (v t) t)
    (_ : ∀ t∈I,∀ i,HasDerivAt (fun r=>v r i)
      (∑ j ∈ Finset.univ.erase i, ((G*m j) / (√((q t j-q t i) ⬝ᵥ (q t j-q t i)))^3)
        • (q t j-q t i)) t)
    (_ : ∀ᶠ t in atTop,t∈I) (_ : Apart u)
    (_ : Tendsto (fun t=>t⁻¹ • q t) atTop (𝓝 u))
    (_ : ∀ᶠ t in atTop,∃ n : V ℝ,n ≠ 0 ∧ ∀ i j,(q t i-q t j) ⬝ᵥ n=0)
    (_ : ∃ e : V ℝ,e≠0 ∧ ∀ i j,∃ r : ℝ,u i-u j=r • e),
    ∃ n : V ℝ, n ≠ 0 ∧ ∀ t∈I, ∀ i j, (q t i-q t j) ⬝ᵥ n=0 := by
  obtain ⟨P,n,f⟩:=restriction
  refine ⟨P,n,?_⟩
  intro m G I q v u e
  have h : ratios m=![m 1/m 0,m 2/m 0,m 3/m 0] := by
    funext i; fin_cases i <;> rfl
  exact f m (by rwa [h])

end LineOpen
