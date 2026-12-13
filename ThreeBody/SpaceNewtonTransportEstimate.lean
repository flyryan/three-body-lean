module

public import ThreeBody.SpaceNewtonTransportAtStart

/-! # The transported error stays inside the verified comparison curve. -/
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
variable {U W Z : Vec} {p q : Coeff} {l l' : Lines} {R : ℕ} {c : Column}
variable {ms : List Report} {cuts : Fin (ms.length+1) → ℚ}
  {ws : Fin ms.length → Surface.Ports} {bs : List Bundle}

variable (hl : L.Matches M₀) (hn : Tight.Nearby L δ M)
  (hg : Tight.Valid L δ B₀ b.g) (h₀ : Starts b) (hp : Holds B₀ F)
  (hf : Dynamics M F)

include hl hn hg h₀ hp hf

lemma differential (hx : x ∈ Icc (0:ℝ) 1) :
    let μ := parameter M L
    let p := proposal L δ b B₀
    HasDerivAt (rest b B₀ F μ) (restD b B₀ F μ x) x ∧
    HasDerivAt (restD b B₀ F μ) (restDD M b B₀ F μ x) x ∧
    ‖restDD M b B₀ F μ x‖ ≤ (p.error:ℝ) + p.slope * ‖rest b B₀ F μ x‖ := by
  have h := (hg.estimates hl hn hf hp hx).1
  obtain ⟨h₁,h₂,_⟩ := hg.derivatives hl hn hf hx h.le
  obtain ⟨h₃,h₄⟩ := response_derivative b (diff B₀ F (parameter M L)) x
  exact ⟨h₁.sub h₃,h₂.sub h₄,bound hl hn hg h₀ hp hx h.le⟩

lemma estimate (ha : Legal (proposal L δ b B₀)) :
    let p := proposal L δ b B₀
    let μ := parameter M L
    ‖rest b B₀ F μ 1‖ ≤ (posCost b.g.scale p:ℝ) ∧
    ‖restD b B₀ F μ 1‖ ≤ |(b.g.span:ℝ)| * velCost b.g p := by
  have hc := rest_continuous b B₀ (parameter M L) hf.cont
  have hi := initial_q h₀ hg.scale B₀ F (parameter M L) L δ
  have hv := initial_v h₀ hg.span B₀ F (parameter M L) L δ
  obtain ⟨h₁,h₂⟩ := ha.barrier.compare hc hi hv (a₀ := restDD M b B₀ F (parameter M L))
    (fun _ hx _ => differential hl hn hg h₀ hp hf hx) (right_mem_Icc.mpr zero_le_one)
  exact ⟨h₁.le.trans (pos_ok hg.scale _),h₂.trans (vel_ok hg.scale hg.span _)⟩

theorem endpoint (ha : Legal (proposal L δ b B₀)) :
    let p := proposal L δ b B₀
    let μ := parameter M L
    let a := b.g.after B₀
    Leftover b (diff B₀ F μ) (F a.time - realize a.q)
      (deriv F a.time - realize a.v) (posCost b.g.scale p) (velCost b.g p) := by
  obtain ⟨hq,hv⟩ := estimate hl hn hg h₀ hp hf ha
  simp only [rest,positionError,mul_one] at hq
  simp only [restD,velocityError,mul_one] at hv
  have hs : (b.g.span:ℝ) ≠ 0 := by exact_mod_cast hg.span.ne'
  simp only [Leftover,Panel.after,Rat.cast_add,terminal_ok,Rat.cast_one,inv_one,one_smul]
  refine ⟨hq,?_⟩
  rw [←mul_le_mul_iff_right₀ (norm_pos_iff.mpr hs),←norm_smul,
    smul_sub,smul_sub,smul_inv_smul₀ hs,smul_inv_smul₀ hs,Real.norm_eq_abs]
  exact hv

end Transport

end Newton

end ThreeBody.Space
