module

public import ThreeBody.SpaceNewtonDecodeSlot

/-! # Genuine indistinguishable physical measurements at distinct starting speeds -/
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

/-- A concrete physical observation with its label and the unique minimum
in the specified window. Time and separation are in physical units. -/
def Witness (M : Masses) (Q V : Triple3) (i : Index) (p : Pair) (y : ℝ) : Prop :=
  ∃ (D : Set ℝ) (F : ℝ → Triple3) (t : ℝ),
    MaximalFlight M Q V D F ∧ Icc (0:ℝ) 12 ⊆ D ∧
    Pass F (leftEnd i) (rightEnd i) p t ∧ output i p F t = y

/-- A one-dimensional continuous launch family. Every maximum solution
is forced to give these readings by agreement on the common domain. -/
theorem one_fails (hl : C.model.Matches M₀) (hn : Tight.Nearby C.model C.perturb M)
    (ho : Sundman.ordinary Q) (hc : ContinuousOn V₀ (Icc (-1:ℝ) 1))
    (hq : ∀ x : ℝ, |x| ≤ 1 → ‖Q-b₁.point C.size x‖ ≤ (b₁.eq:ℝ))
    (hv : ∀ x : ℝ, |x| ≤ 1 → ‖V₀ x-b₁.rate x‖ ≤ (b₁.ev:ℝ))
    (hs : accepts C b₁ ts 12 ws = true)
    (hw : divides C.size b₁.clock ts 12 (ws.map (band C.size)) sevenCuts = true)
    (ht : ts.length = 7) (hb : Bridge C.size ts ht) (i : Index) :
    let p := (selected ts ht i).label
    ∃ x ∈ Ioo (-1:ℝ) (-1/4), ∃ y ∈ Ioo (1/4:ℝ) 1, 1 < 2*y-2*x ∧
      ∃ w : ℝ, Witness M Q (V₀ x) i p w ∧ Witness M Q (V₀ y) i p w := by
  let p := (selected ts ht i).label
  let S := Icc (-1:ℝ) 1
  choose D F H using fun x : ℝ => spatial M Q (V₀ x) ho
  have exp₀ (x : ℝ) (hx : x ∈ S) := slot hl hn (H x) (abs_le.mpr hx)
    (hq x (abs_le.mpr hx)) (hv x (abs_le.mpr hx)) hs hw ht hb i
  have ha : ∀ x ∈ S, Clear M (F x) C.away 12 := fun x hx => (exp₀ x hx).2.1
  have hcont : ContinuousOn (fun x => stateOf (F x) 0) S := by
    have e : (fun x => stateOf (F x) 0) = (fun x => (Q,V₀ x)) := by
      funext x
      exact Prod.ext (H x).position (H x).velocity.deriv
    rw [e]
    exact continuousOn_const.prodMk hc
  choose! f hp he using fun x (hx : x ∈ S) => (exp₀ x hx).2.2
  have ht₀ := output_continuous hcont ha hp
  let read := fun x => output i p (F x) (f x)
  have image (x : ℝ) (hx : x ∈ S) :
      Witness M Q (V₀ x) i p (read x) :=
    ⟨D x,F x,f x,H x,(exp₀ x hx).1,hp x hx,rfl⟩
  obtain ⟨a,ha',b,hb',heq,hd⟩ := ambiguous (v₀:=read) i ht₀ he
  refine ⟨a,ha',b,hb',hd,read a,image a ⟨ha'.1.le,by linarith only [ha'.2]⟩,?_⟩
  rw [heq]
  exact image b ⟨by linarith only [hb'.1],hb'.2.le⟩

end Ribbon.Recover

end Newton

end ThreeBody.Space
