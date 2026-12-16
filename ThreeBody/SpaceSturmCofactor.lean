module

public import ThreeBody.SpaceSturmBezout

/-! # Removing exactly the factors that obstruct inversion. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Row
variable {p q : Row} {v : Bez} {x : ℝ}

lemma is_constant (h : (trim p).length≤1) :
    eval x (realize p) = (tip (trim p) : ℝ) := by
  rw [lead_trim]
  by_cases hp : realize p=0
  · simp [hp]
  rw [size_trim hp] at h
  have hc : (realize p).natDegree=0 := by omega
  rw [leadingCoeff,hc,eq_C_of_natDegree_eq_zero hc]
  simp

lemma Cert.quotient (j : Cert p q v) (hp : realize p≠0) :
    realize v.d * realize (qr p v.d).1 = realize p := by
  have hd := ne_zero_of_dvd_ne_zero hp j.source
  rw [quotient_ok p hd]
  exact EuclideanDomain.mul_div_cancel' hd j.source

lemma Cert.cofactor (j : Cert p q v) (hp : realize p≠0) (h : ¬ (trim v.d).length≤1) :
    realize (qr p v.d).1≠0 ∧ (trim (qr p v.d).1).length < (trim p).length := by
  have hd := ne_zero_of_dvd_ne_zero hp j.source
  have he := j.quotient hp
  have hr := right_ne_zero_of_mul (he.symm ▸ hp)
  refine ⟨hr,?_⟩
  rw [size_trim hr,size_trim hp,←he,natDegree_mul hd hr]
  rw [size_trim hd] at h
  omega

/-- Find an inverse only where the requested entry is nonzero.
Discarding a nonconstant common divisor retains every such root,
including multiple roots of the input polynomial. -/
def awayInverse (q : Row) : ℕ → Row → Row
  | 0,_ => []
  | n+1,p =>
    let v := combination (trim q).length p q
    if (trim v.d).length≤1 then times (tip (trim v.d))⁻¹ v.b
    else awayInverse q n (qr p v.d).1

theorem away_ok (n : ℕ) (p q : Row) (hp : realize p≠0)
    (hs : (trim p).length≤n) (hz : eval x (realize p)=0) (hq : eval x (realize q)≠0) :
    eval x (realize (awayInverse q n p)) = (eval x (realize q))⁻¹ := by
  induction n generalizing p with
  | zero => rw [size_trim hp] at hs; omega
  | succ n ih =>
    let v := combination (trim q).length p q
    have j : Cert p q v := combination_ok _ _ _ le_rfl
    have hd : eval x (realize v.d)≠0 := by
      obtain ⟨y,he⟩ := j.target
      rw [he,eval_mul] at hq
      exact left_ne_zero_of_mul hq
    rw [awayInverse]
    split
    · rename_i h
      have he := congrArg (eval x) j.linear
      rw [eval_add,eval_mul,eval_mul,hz,mul_zero,zero_add] at he
      rw [times_ok,Rat.cast_inv,eval_mul,eval_C,←is_constant (x:=x) h]
      apply mul_right_cancel₀ hq
      rw [inv_mul_cancel₀ hq,mul_assoc,he,inv_mul_cancel₀ hd]
    rename_i h
    obtain ⟨h₀,h₁⟩ := j.cofactor hp h
    have hu := congrArg (eval x) (j.quotient hp)
    rw [eval_mul,hz] at hu
    exact ih _ h₀ (Nat.le_of_lt_succ (h₁.trans_le hs)) ((mul_eq_zero.mp hu).resolve_left hd)

end Row

end ThreeBody.Space.RootSigns
