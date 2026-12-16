module

public import ThreeBody.SpaceRarityKinematics

/-! # For the chosen split every root on the short interval is feasible -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Cut
open Set Locator

def K : ℝ := 2743/324
def stop : ℝ := 1/64
def F (r t : ℝ) := Locator.test K r t

lemma high : 1<K := by norm_num [K]
lemma pos : 0<K := zero_lt_one.trans high
lemma tpos : 0<stop := by norm_num [stop]
lemma small_time : stop<1/16 := by norm_num [stop]

variable {r t : ℝ}

lemma ample (hr : r∈Icc 0 1) (ht : t∈Icc 0 stop) :
    0<Locator.quotient K r t ∧ 0<Locator.pace K r t ∧
    Locator.loadSq K r t<Locator.pace K r t^2 := by
  have h₁ : (Hull.mk 0 0 281474976710656).holds r := by
    norm_num [Hull.holds,Hull.band,Band.contains,Band.unit]
    constructor <;> linarith only [hr.1,hr.2]
  have h₂ : (Hull.mk 0 0 4398046511104).holds t := by
    norm_num [Hull.holds,Hull.band,Band.contains,Band.unit]
    unfold stop at ht
    constructor <;> linarith only [ht.1,ht.2]
  exact Hull.ample_ok (Hull.of_get Arc.Slice.tilt_exact) h₁ h₂ (by decide +kernel)

lemma initial (hr : 0<r) : F r 0<0 := by
  have hx : 0<2575+125*r := by positivity
  simp only [F,Locator.test,Locator.small,show (0:ℝ)^2=0 by norm_num,
    show (0:ℝ)^4=0 by norm_num,mul_zero,sub_zero,add_zero,zero_mul,zero_sub]
  exact neg_neg_of_pos (by positivity)

lemma thin (ht : 0<t) (hu : t<1/16) (hr : 0<r) (hn : 0<quotient K r t) :
    meanSq K r t+diffSq K r t<1/36 := by
  have hp := (Locator.parts (r:=r) (det_pos ht hu pos).ne').1
  rw [square] at hp ⊢
  unfold Frame.pressure at hp
  apply lt_of_mul_lt_mul_right _ (show 0≤36-150*t by linarith)
  linarith only [hp,ht,hr,mul_pos ht (mul_pos ht hn)]

theorem room (hr : 0<r) (hb : r≤1) (ht : t ∈ Icc 0 stop) (hf : F r t=0) :
    Room K r t := by
  have h₀ : 0<t := ht.1.lt_of_ne (fun he => (initial hr).ne (he.symm ▸ hf))
  have h₁ := ht.2.trans_lt small_time
  have hd := (det_pos h₀ h₁ pos).ne'
  obtain ⟨hn,hg,hl⟩ := ample ⟨hr.le,hb⟩ ht
  have hs := scale_formula K r t hd
  have he := (mul_eq_zero.mp (hs.trans hf)).resolve_right (pow_ne_zero 2 hd)
  refine ⟨h₀,h₁,?_,hn,thin h₀ h₁ hr hn,he,hg.le,hl.le⟩
  have hpos : 0<4*(K*t)-3*t := by linarith only [h₀,mul_lt_mul_of_pos_right high h₀]
  have he' := sub_eq_zero.mp he
  by_contra! hm
  have hu := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num : (0:ℝ)≤278784) hm) h₀.le) (pow_pos hpos 3).le
  rw [he'] at hu
  exact hu.not_gt (by positivity)

end Cut

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
