module

public import ThreeBody.SpaceSturmTrim

/-! # One step of exact long division lowers the trimmed length. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Row

/-- A monomial to remove the leading term of p using q. -/
def factor (p q : Row) :=
  shift ((trim p).length-(trim q).length) [tip (trim p)/tip (trim q)]

def remove (p q : Row) := trim (minus p (product q (factor p q)))

theorem constant (a : ℚ) : realize [a]=C (a:ℝ) := by simp [realize]

theorem remove_ok (p q : Row) :
    realize (remove p q)=realize p-realize q*realize (factor p q) := by
  rw [remove,trim_ok,minus_ok,product_ok]

variable {p q : Row}

theorem quotient_term (hp : realize p≠0) (hq : realize q≠0) :
    realize (factor p q) = X^((realize p).natDegree-(realize q).natDegree) *
      C ((realize p).leadingCoeff/(realize q).leadingCoeff) := by
  rw [factor,shift_ok,constant,Rat.cast_div,lead_trim,lead_trim,
    size_trim hp,size_trim hq,Nat.add_sub_add_right]

lemma enough_length (hq : realize q≠0) (h : (trim q).length≤(trim p).length) :
    realize p≠0 ∧ (realize q).natDegree ≤ (realize p).natDegree := by
  rw [size_trim hq] at h
  have hp : realize p≠0 := by
    intro he
    rw [(trim_iff _).mpr he,List.length_nil] at h
    omega
  rw [size_trim hp] at h
  exact ⟨hp,by omega⟩

theorem remove_lt (hq : realize q≠0) (h : (trim q).length≤(trim p).length) :
    (trim (remove p q)).length < (trim p).length := by
  obtain ⟨hp,hn⟩ := enough_length hq h
  have h₀ := leadingCoeff_ne_zero.mpr hp
  have h₁ := leadingCoeff_ne_zero.mpr hq
  have hr := div_ne_zero h₀ h₁
  apply desc
  rw [remove_ok,quotient_term hp hq,←mul_assoc]
  apply degree_sub_lt_left _ hp
  · rw [leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_X_pow,leadingCoeff_C,
      mul_one,mul_div_cancel₀ _ h₁]
  rw [degree_mul_C hr,degree_mul,degree_X_pow,degree_eq_natDegree hp,degree_eq_natDegree hq,
    ←Nat.cast_add,Nat.add_sub_of_le hn]

lemma small (hq : realize q≠0) (h : (trim p).length<(trim q).length) :
    realize p % realize q=realize p := by
  apply (mod_eq_self_iff hq).mpr
  by_cases hp : realize p=0
  · rw [hp,degree_zero]
    exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hq)
  rw [size_trim hp,size_trim hq] at h
  rw [degree_eq_natDegree hp,degree_eq_natDegree hq]
  exact_mod_cast Nat.lt_of_succ_lt_succ h

end Row

end ThreeBody.Space.RootSigns
