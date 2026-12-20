module

public import EqualStep.InclinedCheck
public import EqualStep.Modular

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Inclined
set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

set_option exponentiation.threshold 1024

lemma inverse101 : Reject.checkMod 620 101 elim0 elim1 mu mv mc=true := by decide +kernel

lemma impossible (k : Trial r a t p w) (q : cutP t r=0)
    (ha : a≠0) (h : 0<r) (b : ¬(r=1 ∧ t=1)) : False := by
  have i : Sound bin [a,t] m0 a := by
    apply (generator _ _ _).congr;norm_num [bin,tag]
  have j : Sound bin [a,t] t0 t := by
    apply (generator _ _ _).congr;norm_num [bin,tag]
  obtain ⟨g,r₉,r₁₀⟩:=rows k q (factor_ne ha h b q)
  have e:=pow_ne_zero 12 (excluded h b q).2.2.2
  have v:=(high_ok j).power 12
  have l:=eliminate i j v nine g r₉ (by decide) e
  have y:=eliminate i j v ten g r₁₀ (by decide) e
  let _ : Fact (Nat.Prime 101) := ⟨by decide +kernel⟩
  exact Reject.incompatible inverse101 (by decide +kernel) (by decide +kernel) l y

theorem no_half_shear (e : a≠0) (h : 0<r) (b : ¬(r=1 ∧ t=1)) (q : cutP t r=0)
    (d : Script r a β 1 t p w J P L N) (x : β=1/2 ∨ β= -1/2) : False := by
  obtain ⟨_,_,_,k,v⟩:=reduce e h b q d x
  exact impossible v q k h b
end Inclined

end EqualStep.Pack
