module

public import LineGuard.Forces

@[expose] public section
noncomputable section
namespace LineGuard
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

open EqualStep Tilt Four Strait Beam
variable {m : Label→ℝ} {o i j : Label} {x y z : V ℝ}
  {q v : ℝ→Row Label ℝ} {u b : Row Label ℝ} {I : Set ℝ}
  {α β γ σ ρ δ c r t p : ℝ}

variable {j₂ j₃ : ℝ}
def factor (m : Label→ℝ) := m 0 / 195

def mass (m : Label→ℝ) (i : Label) := m i / factor m

def rate (m : Label→ℝ) (ν σ : ℝ) := 2*ν * |σ|^3 / factor m

lemma mass_zero (hm : 0 < m 0) : mass m 0 = 195 := by
  dsimp [mass,factor]
  field_simp

lemma Graded.eq (a : Graded u x σ j₂ j₃) (g : Firth.CenteredLine m u (-(2*ν))) :
    Balanced (mass m) j₂ j₃ (rate m ν σ) := by
  have p (i : Label) : pull j₂ j₃ (mass m) i = pull j₂ j₃ m i / factor m := by
    rw [pull,pull,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    unfold mass
    ring
  intro i
  rw [p,p,←sub_div,a.balance g,rate]
  ring

lemma Balanced.positive {l : ℝ} (w : Balanced m j₂ j₃ l) (hm : ∀ i, 0 < m i)
    (h : 2<j₂) (k : j₂<j₃) : 0 < l := by
  obtain ⟨-,-,-,-,g⟩:=(w.centrality h k)
  have v₀ := hm 0
  have v₁ := hm 1
  have v₂ := hm 2
  have v₃ := hm 3
  have j : 0 < j₂ := by linarith
  have j' : 0 < j₃ := by linarith
  have e : 0 < j₃-2 := by linarith
  have e' : 0 < j₃-j₂ := by linarith
  apply pos_of_mul_pos_right _ j'.le
  rw [show j₃*l=m 1/4+m 2/j₂^2+m 3/j₃^2+
    m 0/j₃^2+m 1/(j₃-2)^2+m 2/(j₃-j₂)^2 by linear_combination g]
  positivity

lemma InOrder.central (d : InOrder u j₂ j₃) (h : 2<j₂) (k : j₂<j₃)
    (g : Separate m I q v u) (e : ¬Beam.Independent m u) :
    ∃ ν b, Central m I q v u b ν := by
  unfold Beam.Independent at e
  obtain ⟨r,w⟩:=not_not.mp e
  obtain ⟨x,y,z,f,a⟩:=(d.straight g.away).choose
  have ax := d.frame g.away f a.en
  have w' : Firth.CenteredLine m u (-(2*(-r/2))) := by
    rw [show -(2*(-r/2))=r by ring]
    exact w
  have e₀ : Balanced m j₂ j₃ (2*(-r/2)*|axis u 0 x 1/2|^3) := by
    intro i
    rw [ax.balance w',neg_mul]
  have hl:=e₀.positive g.run.mass h k
  have hs : 0 < -r/2 := by
    by_contra! h'
    exact hl.not_ge (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h') (by positivity))
  obtain ⟨b,hb⟩:=g.constant
  exact ⟨-r/2,b,g,hs,w',hb⟩

end LineGuard
