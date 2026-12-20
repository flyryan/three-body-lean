module

public import Jetty.Cancel

@[expose] public section
noncomputable section
namespace Jetty
open Set Filter Topology Horizon Brine
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "coef" => (PowerSeries.coeff (R:=ℝ))
variable {f g h k : ℝ→ℝ} {A B C E F K H : ps} {x a b c : ℝ}
variable {Ω:Type} [Field Ω] {w v:Profile}
variable {P:Spot Ω w} {u y z d e r:Ω}
def line (a b:ℝ) := pc a+pc b*px
def load (w:Profile) (c a b:ℝ) := (pc c*line a b)*invr w^5

def Spot.lin (P:Spot Ω w) (a b:ℝ) := P.ext a + P.ext b*P.pt

lemma Clear.line (P:Spot Ω w) (a b:ℝ) : Clear P (Jetty.line a b) (P.lin a b) :=
  (fixed a).add ((fixed b).mul variableX)

lemma Spot.lin_ne (P:Spot Ω w) (h : ¬(a=0 ∧ b=0)) : P.lin a b≠0 :=
  fun e=>h (P.linear _ _ e)

lemma Spot.same (P:Spot Ω w) (n:ℕ) : Pole P n (invr w^n) 1 := by
  unfold Pole
  rw [←mul_pow,P.branch.inverse,one_pow]
  exact Clear.one P

lemma Spot.other (P:Spot Ω w) (b:Branch v (denom v) (invr v)) (k:w≠v) :
    Clear P (invr v) (1/P.read (lifted v)) :=
  (Clear.one P).over (Clear.radical v b) (fun e=>k (P.sole b e)) b.inverse.symm

lemma Spot.weak (P:Spot Ω w) (b:Branch v (denom v) (invr v)) {n:ℕ} (h:0<n) :
    ∃ c:Ω, Pole P n (invr v^n) c := by
  by_cases k:w=v
  · subst v;exact ⟨1,P.same n⟩
  · exact ⟨_,Pole.lower ((P.other b k).pow _) h⟩

variable {a₁ k₁ l₁ p h₁ t₁ t₂:ps}
variable {x₁ x₂ x₃:ℝ} {a₁' a₂' b₁ b₂ c₁ c₂:ℝ}

lemma Spot.unique_load (P:Spot Ω w) (b:Branch v (denom v) (invr v)) (k:w≠v) :
    Pole P 5 (load w c₁ a₁' b₁ + load v c₂ a₂' b₂) (P.ext c₁*P.lin a₁' b₁) := by
  have d:=((P.same 5).times ((Clear.fixed c₁).mul (Clear.line P a₁' b₁)))
  have g:=Pole.lower (((Clear.fixed c₂).mul (Clear.line P a₂' b₂)).mul
    ((P.other b k).pow 5)) (by decide : 0<5)
  simpa only [load,add_zero,mul_one] using d.add g

lemma Spot.shared_load (P:Spot Ω w) :
    Pole P 5 (load w c₁ a₁' b₁ + load w c₂ a₂' b₂)
      (P.ext (c₁*a₁'+c₂*a₂')+P.ext (c₁*b₁+c₂*b₂)*P.pt) := by
  have d (x r s:ℝ):=(P.same 5).times ((Clear.fixed x).mul (Clear.line P r s))
  unfold load
  have g:=(d c₁ a₁' b₁).add (d c₂ a₂' b₂)
  simp only [Spot.lin, mul_one] at g
  refine Clear.congr g rfl ?_
  simp only [map_add,map_mul]
  ring

end Jetty
