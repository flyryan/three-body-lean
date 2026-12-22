module

public import LinePivot.Coordinates

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset LineJet

/-! When the centered diagram and the masses at the row t=1 are
symmetric, every pure transverse moment has one more zero. -/

open Polynomial

namespace Frame
variable (F : Frame)

lemma node_one : F.D 1≠0 := by
  have a:=F.first
  have b:=F.last
  have y : 1<F.bit := by
    rw [bit,lt_div_iff₀ (by linarith : 0<F.u)]
    linarith
  have z:=y.trans F.bit_lt
  exact mul_ne_zero (mul_ne_zero one_ne_zero (sub_ne_zero.mpr y.ne)) (sub_ne_zero.mpr z.ne)

def Paired : Prop := ∀ n : ℕ,0<n → F.edgeOut 1 n 0=0

namespace Paired
variable {F : Frame} (h : F.Paired)
include h

lemma cancel {n : ℕ} (e : 2≤n) :
    ∃ q : ℝ[X], q.natDegree≤n-2 ∧
      ∀ x : ℝ,F.D x≠0 → F.quotient x n=(x-1)*q.eval x := by
  obtain ⟨p,d,f⟩:=F.divide (n:=n) (by omega)
  have g:=h n (by omega)
  rw [f] at g
  obtain ⟨q,k,z⟩:=remove_root (p:=p) (n:=n-2) (by omega)
    ((mul_eq_zero.mp g).resolve_left F.node_one)
  refine ⟨q,k,fun x i=>?_⟩
  rw [quotient,f,mul_div_cancel_left₀ _ i,z]

lemma constant :
    ∃ b : ℝ, ∀ x : ℝ, F.D x≠0 → F.c x=b*(x-1) := by
  obtain ⟨q,d,f⟩:=h.cancel (n:=2) le_rfl
  refine ⟨-q.coeff 0,fun x n=>?_⟩
  rw [c,f x n]
  have r : q.eval x = q.coeff 0 := by
    calc
      q.eval x = (Polynomial.C (q.coeff 0)).eval x := by
        exact congrArg (eval x) (eq_C_of_natDegree_le_zero d)
      _ = _ := eval_C
  rw [r]
  ring

lemma pure {ι : Type} {a : Axis ι} {t m : ι→ℝ} (z : Track a t m)
    (u : ∀ i,F.Good (t i) (m i)) (n : ℕ) :
    Small a (n+1) (fun i=>F.quotient (t i) (n+3)/F.c (t i)) := by
  obtain ⟨q,d,f⟩:=h.cancel (n:=n+3) (by omega)
  obtain ⟨b,w⟩:=h.constant
  obtain ⟨p,k,g⟩:=z.horizontal
  have B : Small a (n+1) (fun i=>q.eval (t i)) := by
    refine ⟨q.comp p,?_,fun i=>?_⟩
    · rw [natDegree_comp]
      exact (Nat.mul_le_mul d k).trans (by rw [Nat.mul_one];omega)
    rw [eval_comp,g]
  refine (B.scale b⁻¹).congr ?_
  intro i
  have j:=(u i).node
  have e:=(u i).amplitude
  rw [w _ j] at e
  have y:=(mul_ne_zero_iff.mp e).1
  have l:=(mul_ne_zero_iff.mp e).2
  rw [f _ j,w _ j]
  field_simp

end Paired
end Frame

end

end LineChart
