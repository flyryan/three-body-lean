module

public import Jetty.Test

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
inductive Clear (P : Spot Ω w) : ps→Ω→Prop
  | fixed (a:ℝ) : Clear P (pc a) (P.ext a)
  | variableX : Clear P px P.pt
  | radical (v:Profile) (b : Branch v (denom v) (invr v)) :
      Clear P (denom v) (P.read (lifted v))
  | add {A B:ps} {y z:Ω} (p : Clear P A y) (q : Clear P B z) : Clear P (A+B) (y+z)
  | mul {A B:ps} {y z:Ω} (p : Clear P A y) (q : Clear P B z) : Clear P (A*B) (y*z)
  | over {A B C:ps} {y z:Ω} (p : Clear P A y) (q : Clear P B z) (h : z≠0)
      (b : A=B*C) : Clear P C (y/z)

namespace Clear

lemma test (b : Clear P A y) : Test P A y := by
  induction b with
  | fixed a =>
    have v:=Test.given P (embed (Polynomial.C a))
    rw [to_poly,Polynomial.coe_C] at v
    exact v
  | variableX =>
    have v:=Test.given P (embed Polynomial.X)
    rw [to_poly,Polynomial.coe_X] at v
    exact v
  | radical v _ => exact Test.given P (lifted v)
  | add _ _ h k=>exact h.add k
  | mul _ _ h k=>exact h.mul k
  | over _ _ e b h k=>exact h.over k e b

lemma congr (p:Clear P A y) (h:A=B) (l:y=z) : Clear P B z := h ▸ l ▸ p
lemma zero (P:Spot Ω w) : Clear P 0 0 := by simpa using fixed (P:=P) 0
lemma one (P:Spot Ω w) : Clear P 1 1 := by simpa using fixed (P:=P) 1
lemma nat (P:Spot Ω w) (n:ℕ) : Clear P n n := by simpa using fixed (P:=P) (n:ℝ)
lemma unique (p:Clear P A y) (q:Clear P A z) : y=z := p.test.unique q.test
lemma ne (p:Clear P A y) (k:y≠0) : A≠0 :=
  fun e=>k (p.unique (e.symm ▸ zero P))
lemma neg (p:Clear P A y) : Clear P (-A) (-y) := by
  simpa using (fixed (P:=P) (-1)).mul p
lemma sub (p:Clear P A y) (q:Clear P B z) : Clear P (A-B) (y-z) := by
  simpa only [sub_eq_add_neg] using p.add q.neg

lemma pow (p:Clear P A y) (n:ℕ) : Clear P (A^n) (y^n) := by
  induction n with
  | zero=>simp only [pow_zero];exact one P
  | succ n ih=>rw [pow_succ,pow_succ];exact ih.mul p

lemma scale (p:Clear P A y) (n:ℕ) : Clear P ((n:ps)*A) ((n:Ω)*y) :=
  (nat P n).mul p

lemma at_root (P:Spot Ω w) : Clear P (denom w) 0 :=
  (radical w P.branch).congr rfl P.singular

lemma factor (P:Spot Ω w) : Clear P (poly w) 0 :=
  ((at_root P).pow 2).congr P.branch.square (by simp)

end Clear

end Jetty
