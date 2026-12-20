module

public import EqualStep.LevelTable
public import EqualStep.Combination
public import EqualStep.Modular

@[expose] public section
namespace EqualStep.Pack
open Finset

namespace Level

def gap (s : Site) (y : Wire) : Wire :=
  times s (times s y (sub y (constant s 1)))
    (times s (total (scale s 22 y) (constant s 63)) (total (scale s 63 y) (constant s 22)))

def multiplier (s : Site) (y : Wire) (n k : ℕ) :=
  times s (power s (gap s y) n) (power s (total y (constant s 1)) k)

noncomputable def factor (r : ℝ) (n k : ℕ) :=
  (r*(r-1)*((22*r+63)*(63*r+22)))^n*(r+1)^k

lemma multiplier_ok {s : Site} {X : List ℝ} {y : Wire} {r : ℝ}
    (j : Sound s X y r) (n k : ℕ) : Sound s X (multiplier s y n k) (factor r n k) := by
  have v:=(j.multiply (j.diff (const s X 1))).multiply
    (((j.scaleBy 22).add (const s X 63)).multiply ((j.scaleBy 63).add (const s X 22)))
  simpa only [factor,multiplier,gap,Int.cast_ofNat,Int.cast_one]
    using (v.power n).multiply ((j.add (const s X 1)).power k)

lemma factor_ne {r : ℝ} (h : 0<r) (e : r≠1) (n k : ℕ) : factor r n k≠0 := by
  have a:=mul_ne_zero h.ne' (sub_ne_zero.mpr e)
  exact mul_ne_zero (pow_ne_zero n (mul_ne_zero a (by positivity))) (by positivity)

lemma points {m : ℕ} (b : ℕ) (em : 1<m) (t r : ℝ) :
    Sound ⟨b,[m]⟩ [t,r] (unit ⟨b,[m]⟩ 1) t ∧ Sound ⟨b,[m]⟩ [t,r] (unit ⟨b,[m]⟩ m) r := by
  have h : 0<m := by omega
  constructor
  · apply (generator _ _ _).congr
    simp [tag,Nat.mod_eq_of_lt em,Nat.div_eq_of_lt em]
  · apply (generator _ _ _).congr
    simp [tag,Nat.div_self h]

end Level

end EqualStep.Pack
