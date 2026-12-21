module

public import LineSpan.Grade

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr


variable {E : Env} {F : ℝ→Env} {P W : Expr}
variable {k d m : ℕ}

lemma top_correct (h : Track E F P W) (u : (top P W m d k).1=true) :
    AtMost d (fun x=>LineJet.read (F x) k) (val E (top P W m d k).2) := by
  induction m generalizing d k with
  | zero => simp [top] at u
  | succ m ih =>
    rw [top] at u ⊢
    by_cases a : 5∣k
    · rw [ite_eq_left a] at u ⊢
      by_cases l : d=0
      · simp [l] at u
      rw [ite_eq_right l] at u ⊢
      have y:=(AtMost.linear).times (ih u)
      rw [show 1+(d-1)=d by omega,one_mul] at y
      simpa only [key_value (p:=5) _ a (by decide),h.a,id_eq] using y
    · rw [ite_eq_right a] at u ⊢
      by_cases b : 7∣k
      · rw [ite_eq_left b] at u ⊢
        by_cases l : d=0
        · simp [l] at u
        rw [ite_eq_right l] at u ⊢
        simp only [boost,eval_mul] at u ⊢
        have y:=h.pitch.times (ih u)
        rw [show 1+(d-1)=d by omega] at y
        simpa only [key_value (p:=7) _ b (by decide)] using y
      · rw [ite_eq_right b] at u ⊢
        by_cases c : 11∣k
        · rw [ite_eq_left c] at u ⊢
          by_cases l : d<2
          · simp [l] at u
          rw [ite_eq_right l] at u ⊢
          simp only [boost,eval_mul] at u ⊢
          have y:=h.height.times (ih u)
          rw [show 2+(d-2)=d by omega] at y
          simpa only [key_value (p:=11) _ c (by decide)] using y
        · rw [ite_eq_right c]
          simp only [off,read_off h _ k a b c]
          split
          · rename_i f
            subst d
            simpa [eval_atom] using AtMost.const 0 (LineJet.read E k)
          · rename_i f
            rw [eval_nat,Nat.cast_zero]
            simpa only [ite_eq_right f] using AtMost.const d (LineJet.read E k)

end LineSpan
