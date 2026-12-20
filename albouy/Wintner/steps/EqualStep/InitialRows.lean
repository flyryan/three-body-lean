module

public import EqualStep.Leading

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

def here : Site := ⟨2^128,[4,4,4,5,5]⟩
def args := Data.mk (times here (unit here 4) (unit here 1)) (unit here 4) (unit here 16)
    (constant here 1) (unit here 64) (unit here 320) (unit here 1600)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

theorem checked4 : expected here args 2 (test4 here args (unit here 1))=true := by decide +kernel

theorem checked5 : expected here args 3 (test5 here args (unit here 1))=true := by decide +kernel

lemma initial_data (r a β t p w : ℝ) : Given here [r,a,β,t,p,w] args r a β 1 t p w := by
  refine ⟨Sound.multiply ?_ ?_,?_,?_,Sound.unit _ _,?_,?_,?_⟩
  all_goals
    try simp only [args]
    apply (generator _ _ _).congr
    norm_num [here,tag]

theorem equations (h : Script r a β 1 t p w J P L N) (a₀ : a≠0) :
    β*cutP t r=0 ∧
    3*((4*(β*β)-1)*cutJ t r)=cutP t r*(252*p+36029*(a*β*(r+1))) := by
  have c:=initial_data r a β t p w
  have q : Sound here [r,a,β,t,p,w] (unit here 1) r := by
    apply (generator _ _ _).congr;norm_num [here,tag]
  have x:=c.force_zero h (c.test4 q) checked4
  have y:=c.force_zero h (c.test5 q) checked5
  rw [mul_assoc a] at x
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp x).resolve_left (by norm_num))).resolve_left a₀,
    sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp y).resolve_left
      (by norm_num))).resolve_left a₀)⟩

end EqualStep.Pack
