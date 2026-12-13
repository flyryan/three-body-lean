module

public import ThreeBody.SpaceNewtonTransportRemainder

/-! # An explicit response for the three independent gravitational parameters. -/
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

def load (u : E) (p : Triple3) : Triple3 :=
  (u 1 • p.1 + u 2 • p.2.2, u 2 • p.2.1 - u 0 • p.1,
    -(u 0 • p.2.2) - u 1 • p.2.1)

lemma load_smul (μ : E) (z : ℝ) (P : Triple3) :
    load μ (z • P) = z • load μ P := by
  simp only [load,Prod.smul_mk,Prod.smul_fst,Prod.smul_snd]
  congr 1
  · module
  congr 1 <;> module

lemma load_sub (μ : E) (P Q : Triple3) :
    load μ P - load μ Q = load μ (P-Q) := by
  simp only [load,Prod.mk_sub_mk,Prod.fst_sub,Prod.snd_sub]
  congr 1
  · module
  congr 1 <;> module

lemma load_bound (hm : ∀ i : Fin 3, |μ i| ≤ α) (hp : ‖P‖ ≤ ρ) :
    ‖load μ P‖ ≤ 2*α*ρ := by
  have hn := (abs_nonneg _).trans (hm 0)
  obtain ⟨ha,hb,hc⟩ := split_bound hp
  have h (i : Fin 3) {u : E} (hu : ‖u‖ ≤ ρ) : ‖μ i • u‖ ≤ α*ρ := by
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (hm i) hu (norm_nonneg _) hn
  rw [two_mul,add_mul]
  apply join_bound
  · exact (norm_add_le _ _).trans (add_le_add (h 1 ha) (h 2 hc))
  · exact (norm_sub_le _ _).trans (add_le_add (h 2 hb) (h 0 ha))
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  exact add_le_add (h 0 hc) (h 1 hb)

lemma load_accel (hl : L.Matches M₀) (M : Masses) (P : Triple3) :
    M.accel P - M₀.accel P = load (parameter M L) (pulls P) := by
  rw [Tight.change_law,load,parameter,←hl.1,←hl.2.1,←hl.2.2]
  rfl

lemma load_error (hn : Tight.Nearby L δ M) (hd : 0 < d)
    (hp : Apart P d) (hq : Apart Q d) (hh : ‖Q-P‖ ≤ ρ) :
    ‖load (parameter M L) (pulls Q) - load (parameter M L) (pulls P)‖ ≤
      8*(δ:ℝ)*ρ/d^3 := by
  rw [load_sub]
  have he {a b : E} (ha : d ≤ ‖a‖) (hb : d ≤ ‖b‖) (hc : ‖a-b‖ ≤ 2*ρ) :
      ‖pull a - pull b‖ ≤ 2 * (2*ρ) / d^3 :=
    (pull_lip hd ha hb).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by norm_num)) (by positivity))
  obtain ⟨a,b,c⟩ := split_bound (gaps_close hh)
  have hp' : ‖pulls Q - pulls P‖ ≤ 2 * (2*ρ) / d^3 :=
    join_bound (he hq.1 hp.1 a) (he hq.2.1 hp.2.1 b) (he hq.2.2 hp.2.2 c)
  exact (load_bound (parameter_bound hn) hp').trans_eq (by ring)

end Transport

end Newton

end ThreeBody.Space
