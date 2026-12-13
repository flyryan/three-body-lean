module

public import ThreeBody.SpaceNewtonPanel

/-! # Acceptance implies a continuous Newtonian enclosure on the entire step -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

open Local
variable {p q : Coeff} {b c : ℤ}

variable {U Vₚ W : Vec} {l l₁ l₂ : Lines} {R : ℕ}

variable {L : Law} {J : Whole} {r δ ε η : ℚ}

open Search
variable {g : Panel} {B₀ B₁ : Box}

theorem Panel.Valid.proof (hg : g.Valid L B₀) (hl : L.Matches M) (hb : Holds B₀ F) :
    Section M F B₀.time g.span g.gap g.dq g.dv (g.charge L) g.path g.tangent g.second := by
  refine ⟨by exact_mod_cast hg.2.1,by exact_mod_cast hg.2.2.1,
    by exact_mod_cast hg.2.2.2.1,by exact_mod_cast hg.2.2.2.2.1,hg.charge_nonneg hl,
    curve_deriv _ _,curve_deriv _ _,fun _ => hg.margin,fun _ => hg.residual hl,?_,?_⟩
  · have hh : (g.qStart B₀:ℝ) + |(g.span:ℝ)| * g.dv < (g.dq:ℝ) := by
      exact_mod_cast hg.2.2.2.2.2.2.1
    exact lt_of_le_of_lt (add_le_add (hb.position _ _) le_rfl) hh
  · have hh : (g.vStart B₀:ℝ) + g.charge L ≤ |(g.span:ℝ)| * g.dv := by
      exact_mod_cast hg.2.2.2.2.2.2.2
    exact (add_le_add (hb.velocity _ hg.2.1 _) le_rfl).trans hh

def Covered (g : Panel) (b : Box) (F : ℝ → Triple3) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1,
    let t := (b.time:ℝ) + g.span*x
    Apart (F t) g.gap ∧ ‖F t - g.path x‖ < (g.dq:ℝ) ∧
      ‖deriv F t - (g.span:ℝ)⁻¹ • g.tangent x‖ ≤ (g.dv:ℝ)

theorem cover (h : check L B₀ g = true) (hl : L.Matches M)
    (H : Dynamics M F) (hb : Holds B₀ F) : Covered g B₀ F :=
  fun _ hx => ((of_decide_eq_true h : g.Valid L B₀).proof hl hb).enclosed H hx

theorem Covered.finish (hc : Covered g B₀ F) : Holds (g.after B₀) F := by
  obtain ⟨_,hq,hv⟩ := hc 1 (right_mem_Icc.mpr zero_le_one)
  simp only [mul_one] at hq hv
  rw [Holds,Panel.after]
  simp only [Rat.cast_add,terminal_ok,Rat.cast_one,inv_one,one_smul]
  exact ⟨hq.le,hv⟩

theorem verifies (h : check L B₀ g = true) (hl : L.Matches M)
    (H : Dynamics M F) (hb : Holds B₀ F) : Holds (g.after B₀) F :=
  (cover h hl H hb).finish

theorem covers_flight (h : check L B₀ g = true) (hl : L.Matches M)
    (H : MaximalFlight M Q V D F) (hb : Holds B₀ (filled M Q V D F))
    (hx : x ∈ Icc (0:ℝ) 1) :
    let u := (B₀.time:ℝ) + g.span*x
    u ∈ D ∧ Apart (F u) g.gap ∧ ‖F u - g.path x‖ < (g.dq:ℝ) ∧
      ‖deriv F u - (g.span:ℝ)⁻¹ • g.tangent x‖ ≤ (g.dv:ℝ) := by
  have hg : g.Valid L B₀ := of_decide_eq_true h
  have hc := cover h hl (dynamics H) hb x hx
  have ht := inside_of_apart (hc.1.ordinary (by exact_mod_cast hg.2.2.1))
  refine ⟨ht,?_⟩
  have he := inside H ht
  dsimp only at hc
  rw [he.eq_of_nhds,he.deriv_eq]
  exact hc

end Newton

end ThreeBody.Space
