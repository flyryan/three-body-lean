module

public import ThreeBody.SpatialRadialLimitCentral
public import ThreeBody.SpatialRadialLimitSeries

/-! # Gram equations as formal series identities -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
namespace ContactSeries.Lift
namespace RadialLimit
open Program
variable {n k : ℕ}

open PowerSeries
lemma row_mk (u : Coeff) : row (PowerSeries.mk u)=u := funext fun n => coeff_mk n u

def area : Series := PowerSeries.mk a
def rate : Series := PowerSeries.mk d
def square : Series := PowerSeries.mk h
def invCube : Series := PowerSeries.mk p
def change : Series := PowerSeries.mk core

lemma derivative : δ area=2*rate := by
  apply PowerSeries.ext
  intro n
  rw [atδ,two,area,rate,coeff_mk,coeff_mk]
  by_cases hn : n=0
  · subst n
    simp [zero.2.1]
  rw [momentum (by omega)]
  ring

lemma rate_eq : δ rate=square-rate+change*area := by
  apply PowerSeries.ext
  intro n
  rw [atδ,map_add,map_sub]
  by_cases hn : n=0
  · subst n
    rw [at_zero]
    simp [area,change,rate,square,zero.2.1,zero.2.2.1,zero.2.2.2.2.1]
  rw [split_pair _ _ (by omega)]
  simp only [area,change,rate,square,row_mk,coeff_mk,zero.2.2.2.2.1,zero.1,
    zero_mul,mul_one,add_zero]
  rw [motion (by omega)]
  ring

lemma square_eq : δ square+2*square=2*(change*rate) := by
  apply PowerSeries.ext
  intro n
  rw [map_add,atδ,two,two]
  by_cases hn : n=0
  · subst n
    rw [at_zero]
    simp [change,rate,square,zero.2.1,zero.2.2.1]
  rw [split_pair _ _ (by omega)]
  simp only [change,rate,square,row_mk,coeff_mk,zero.2.2.2.2.1,zero.2.1,
    zero_mul,mul_zero,zero_add]
  rw [spin_eq (by omega)]
  field_simp

lemma force_eq : change=2-2*invCube := by
  apply PowerSeries.ext
  intro n
  rw [map_sub,two,change,invCube,coeff_mk,coeff_mk]
  have hc : coeff n (2:Series)=if n=0 then (2:ℝ) else 0 := by
    rw [←map_ofNat (PowerSeries.C (R:=ℝ)) 2,coeff_C]
  rw [hc]
  by_cases hn : n=0
  · subst n
    norm_num [zero.2.2.2.1,zero.2.2.2.2.1]
  rw [ite_eq_right hn,zero_sub,neg_mul_eq_neg_mul,force (by omega)]

lemma reciprocal : 2*(area*δ invCube)+3*(δ area*invCube)=0 := by
  apply PowerSeries.ext
  intro n
  have tr (u : Series) : coeff n (3*u)=3*coeff n u := by
    rw [show (3:Series)=2+1 by norm_num,add_mul,map_add,two,one_mul]
    ring
  rw [map_add,two,tr,map_zero]
  by_cases hn : n=0
  · subst n
    rw [at_zero,at_zero,atδ,atδ]
    simp
  have hm : 0<n := by omega
  have hs : row (δ invCube)=weight p := by
    funext j
    rw [row,atδ,invCube,coeff_mk,weight]
  have ht : row (δ area)=weight a := by
    funext j
    rw [row,atδ,area,coeff_mk,weight]
  rw [split_pair _ _ hm,split_pair _ _ hm,hs,ht]
  simp only [atδ,area,invCube,coeff_mk,row_mk,zero.1,zero.2.2.2.1,Nat.cast_zero,zero_mul,
    mul_zero,zero_add,one_mul,mul_one,add_zero]
  have h₀ : (n:ℝ)≠0 := by positivity
  have he := inverse hm
  field_simp at he
  linarith only [he,mid_rate a p n]

end RadialLimit
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
