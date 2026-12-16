module

public import ThreeBody.SpatialRadialLimitRadius

/-! # Two coefficient identities for radius and reciprocal radius -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
namespace ContactSeries.Lift
namespace RadialLimit
open Program
variable {n k : ℕ}

open PowerSeries

def F := row radius
def B := row reciprocalRadius

lemma F_zero : F 0=1 := at_radius
lemma B_zero : B 0=1 := at_reciprocal

lemma product (hn : 0<n) : B n= -F n-mid F B n := by
  have ht := congrArg (coeff n) unit_product
  rw [split_pair _ _ hn,at_radius,at_reciprocal,mul_one,one_mul,coeff_one,
    ite_eq_right hn.ne'] at ht
  change F n+B n+mid F B n=0 at ht
  linarith only [ht]

lemma central (hn : 0<n) :
    ((n:ℝ)*(n+1)-6)*(-F n)=2*mid B B n-4*mid F B n := by
  have ht := congrArg (coeff n) radial
  rw [map_sub,map_add,atδ,atδ,two,map_neg,two,split_pair _ _ hn,
    at_reciprocal,mul_one,one_mul] at ht
  change n*((n:ℝ)*F n)+n*F n-2*F n= -(2*(B n+B n+mid B B n)) at ht
  linarith only [ht,product hn]

lemma start_radius (hn : 0<n) :
    n*F n=d n+mid d B n := by
  have ht := congrArg (coeff n) radius_deriv
  rw [atδ,split_pair _ _ hn,at_reciprocal,mul_one,rate,coeff_mk,coeff_mk,zero.2.1,
    zero_mul,add_zero,row_mk] at ht
  exact ht

lemma start_F : F 1=0 ∧ F 2= -1/2 := by
  have h₁ := start_radius (by decide : 0<1)
  have h₂ := start_radius (by decide : 0<2)
  have hd : d 1=0 := by rw [momentum (by decide),first];ring
  rw [momentum (by decide),prescribed] at h₂
  norm_num [hd,mid] at h₁ h₂
  exact ⟨h₁,by linarith only [h₂]⟩

lemma start_B : B 1=0 ∧ B 2=1/2 := by
  constructor
  · norm_num [product (by decide : 0<1),start_F.1,mid]
  rw [product (by decide : 0<2)]
  norm_num [start_F.2,start_F.1,mid]

lemma other (he : n≠2) : coeff n excess=0 := by
  have ht := congrArg (coeff n) conserved
  rw [atδ,two,←sub_eq_zero,←sub_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr (by exact_mod_cast he))

lemma area_rule (he : n≠2) :
    ((n:ℝ)+4)*(n+1)*a n=4*B n := by
  have ht : δ (δ area)+2*(2*δ area)+δ area+2*(2*area)=
      2*(2*reciprocalRadius)+2*excess := by
    rw [derivative,twice,rate_eq,force_eq,excess,reciprocalRadius]
    ring
  have hv := congrArg (coeff n) ht
  simp only [map_add,atδ,two,other he,area,coeff_mk] at hv
  unfold B row
  linarith only [hv]

end RadialLimit
end ContactSeries.Lift
end ThreeBody.Space.Tidal.LongRange.Impact
