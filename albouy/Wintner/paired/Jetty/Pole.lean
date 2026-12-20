module

public import Jetty.Weighted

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
def Pole (P:Spot Ω w) (n:ℕ) (A:ps) (y:Ω) : Prop := Clear P (denom w^n*A) y

namespace Pole

variable {n m:ℕ}

lemma unique (g:Pole P n A y) (h:Pole P n A z) : y=z := Clear.unique g h

lemma add (g:Pole P n A y) (h:Pole P n B z) : Pole P n (A+B) (y+z) := by
  unfold Pole
  rw [mul_add]
  exact Clear.add g h

lemma sub (g:Pole P n A y) (h:Pole P n B z) : Pole P n (A-B) (y-z) := by
  unfold Pole
  rw [mul_sub]
  exact Clear.sub g h

lemma times (g:Pole P n A y) (h:Clear P B z) : Pole P n (B*A) (z*y) := by
  unfold Pole
  rw [mul_left_comm]
  exact h.mul g

lemma over (g:Pole P n A y) (h:Clear P B z) (e:z≠0)
    (b:A=B*C) : Pole P n C (y/z) := by
  exact Clear.over g h e (by rw [b,mul_left_comm])

lemma raise (g:Pole P n A y) (e:n<m) : Pole P m A 0 := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le e
  unfold Pole
  rw [show n.succ+k=k+1+n by omega,pow_add,pow_succ,mul_assoc]
  exact (((Clear.at_root P).pow k).mul (Clear.at_root P)).mul g |>.congr rfl (by simp)

lemma lower (p:Clear P A y) (e : 0<n) : Pole P n A 0 := by
  exact (show Pole P 0 A y by simpa only [Pole,pow_zero,one_mul] using p).raise e

lemma smooth (g:Pole P n A y) : Pole P (n+2) (δ A) (-(n:Ω)*P.mark*y) := by
  have h:=Clear.derivative g
  have r:=((Clear.rad_derivative P).scale n).mul g
  refine (h.sub r).congr ?_ (by ring)
  rw [δ_mul,←P.branch.square,pow_add]
  cases n with
  | zero=> rw [pow_zero,δ_one]; simp
  | succ n=>
    rw [δ_pow,Nat.cast_succ,pow_succ (denom w) n]
    ring

end Pole

end Jetty
