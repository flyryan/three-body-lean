module

public import ThreeBody.SpaceNewtonEventMinimum

/-! # Enclosing the relative displacement and its first two derivatives -/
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

structure Track where
  scale : ℕ
  q : Vec
  v : Vec
  a : Vec
  dq : ℚ
  dv : ℚ

noncomputable def fitted (R : ℕ) (v : Vec) (x : ℝ) : E :=
  (R:ℝ)⁻¹ • vec v x

structure Tracking (b : Track) (U V A : ℝ → E) : Prop extends PairLaw U V A where
  positive : 0 < b.scale
  first : ∀ x, HasDerivAt (fitted b.scale b.q) (fitted b.scale b.v x) x
  pos : ∀ x ∈ Icc (0:ℝ) 1, ‖U x - fitted b.scale b.q x‖ ≤ (b.dq:ℝ)
  speed : ∀ x ∈ Icc (0:ℝ) 1, ‖V x - fitted b.scale b.v x‖ ≤ (b.dv:ℝ)
  accel : ∀ x ∈ Icc (0:ℝ) 1, ‖A x - fitted b.scale b.a x‖ ≤ (b.dv:ℝ)

def track (g : Panel) (i : Pair) : Track :=
  let v := differentiate g.pos
  ⟨g.scale,pick i (directed g.pos),pick i (directed v),pick i (directed (differentiate v)),
    2*g.dq,2*(|g.span| * g.dv)⟩

lemma fitted_eq (i : Pair) (l : Lines) (R : ℕ) :
    fitted R (pick i (directed l)) = fun x => edge i (curve R l x) := by
  funext x
  unfold edge
  rw [←directed_eq]
  cases i <;> rfl

noncomputable def measuredVelocity (F : ℝ → Triple3) (i : Pair) (t h x : ℝ) :=
  edge i (h • deriv F (t+h*x))

noncomputable def measuredAccel (M : Masses) (F : ℝ → Triple3) (i : Pair) (t h x : ℝ) :=
  edge i (h^2 • M.accel (F (t+h*x)))

theorem tracking (hg : check L B₀ g = true) (hl : L.Matches M)
    (H : MaximalFlight M Q V D F) (hb : At B₀ D F) (i : Pair) :
    Tracking (track g i) (approach F i B₀.time g.span)
      (measuredVelocity F i B₀.time g.span) (measuredAccel M F i B₀.time g.span) := by
  have hv : g.Valid L B₀ := of_decide_eq_true hg
  have hb' := hb.auxiliary H
  have hS := hv.proof hl hb'
  have he (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) := covers_flight hg hl H hb' hx
  have ho (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :=
    ((H.flight.laws _ (he x hx).1).regular
      ((he x hx).2.1.ordinary hS.positive)).2
  refine ⟨⟨?_,?_⟩,hv.1,?_,?_,?_,?_⟩
  · intro x hx
    exact edge_deriv i ((ho x hx).1.hasDerivAt.scomp x (aff_deriv _ _ _))
  · intro x hx
    have ha := ((ho x hx).2.scomp x (aff_deriv _ _ _)).const_smul (g.span:ℝ)
    rw [smul_smul,←sq] at ha
    exact edge_deriv i ha
  · intro x
    simp only [track,fitted_eq]
    exact edge_deriv i (curve_deriv _ _ _)
  · intro x hx
    simp only [track,fitted_eq,Rat.cast_mul,Rat.cast_ofNat]
    exact edge_error i (he x hx).2.2.1.le
  · intro x hx
    have hm := mul_le_mul_of_nonneg_left (he x hx).2.2.2 (norm_nonneg (g.span:ℝ))
    rw [←norm_smul,smul_sub,smul_inv_smul₀ hS.step,Real.norm_eq_abs] at hm
    simp only [track,fitted_eq,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_abs]
    exact edge_error i hm
  intro x hx
  have hm := hS.force hx (hS.stays (dynamics H) hx).le
  have hn := le_trans (le_add_of_nonneg_left (norm_nonneg _)) hS.v₁
  unfold forceError at hm
  rw [←(inside H (he x hx).1).eq_of_nhds] at hm
  simp only [track,fitted_eq,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_abs]
  exact edge_error i (hm.trans hn)

end Newton

end ThreeBody.Space
