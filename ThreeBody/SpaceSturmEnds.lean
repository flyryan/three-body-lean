module

public import ThreeBody.SpaceSturmDivision
public import ThreeBody.SpaceSturmScale

/-! # Exact signs at infinity and positive rescaling. -/
@[expose] public section
open Set Filter Polynomial SignType
open scoped Topology
namespace ThreeBody.Space.RootSigns

namespace Row

def reduce (p : Row) := trim (times |tip (trim p)|⁻¹ p)

def highSign (p : Row) : ℤ := sign (tip (trim p))
def lowSign (p : Row) : ℤ := sign (tip (trim p)*(-1)^((trim p).length-1))

lemma sign_cast (u : ℚ) : sign (u:ℝ) = sign u := by
  rw [sign_apply,sign_apply]
  simp

theorem high_ok (p : Row) : highSign p=(high (realize p) : ℤ) := by
  rw [high,←lead_trim,sign_cast]
  rfl

theorem low_ok (p : Row) : lowSign p=(low (realize p) : ℤ) := by
  by_cases h : realize p=0
  · simp [low_formula,lowSign,h,(trim_iff _).mpr h,tip]
  rw [low_formula,lowSign,size_trim h,Nat.add_sub_cancel,←sign_cast,Rat.cast_mul,
    Rat.cast_pow,Rat.cast_neg,Rat.cast_one,lead_trim]

lemma reduction (p : Row) : ∃ a : ℝ, 0<a ∧ realize (reduce p)=C a*realize p := by
  rw [reduce,trim_ok,times_ok,Rat.cast_inv,Rat.cast_abs,lead_trim]
  by_cases hp : realize p=0
  · exact ⟨1,one_pos,by rw [hp,mul_zero,mul_zero]⟩
  exact ⟨_,inv_pos.mpr (abs_pos.mpr (leadingCoeff_ne_zero.mpr hp)),rfl⟩

lemma trim_reduced (p : Row) : (trim (reduce p)).length=(trim p).length := by
  obtain ⟨a,ha,h⟩ := reduction p
  by_cases hp : realize p=0
  · have h₀ : realize (reduce p)=0 := by rw [h,hp,mul_zero]
    rw [(trim_iff _).mpr hp,(trim_iff _).mpr h₀]
  have h₀ : realize (reduce p)≠0 := h.symm ▸ mul_ne_zero (C_ne_zero.mpr ha.ne') hp
  rw [size_trim h₀,size_trim hp,h,natDegree_C_mul ha.ne']

lemma reduced_ok (p q : Row) : difference (realize p) (realize (reduce q)) =
    difference (realize p) (realize q) := by
  obtain ⟨a,ha,h⟩ := reduction q
  rw [h]
  simpa only [map_one,one_mul] using difference_scale (realize p) (realize q) one_pos ha

end Row

end ThreeBody.Space.RootSigns
