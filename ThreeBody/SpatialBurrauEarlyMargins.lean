module

public import ThreeBody.SpatialBurrauEarlyEnclosure

/-! # From the scaled endpoint data to the spatial escape test -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Burrau
open Seven (masses initial)
variable {P Z : Triple3} {B C U W : E} {j : ℝ}

namespace Early

lemma window_larger (h : window P a b c d e) (he : e ≤ k) :
    window P a b c d k := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨h₀.trans he,h₁.trans he,h₂.trans he,h₃.trans he,h₄.trans he,h₅.trans he⟩

lemma Enclosure.relax (h : Enclosure r signed) : Enclosure r plain := by
  intro Q V D F hp H
  obtain ⟨t,ht,hc,hq,hv⟩ := h hp H
  exact ⟨t,ht.trans (by norm_num [plain,signed]),hc,
    window_larger hq (by norm_num [plain,signed]),
    window_larger hv (by norm_num [plain,signed])⟩

lemma locate (hp : coordinates P plain.position) (hv : speeds Z plain.velocity) :
    Snapshot P Z := by
  obtain ⟨a,b,c,d,e,k⟩ := hp
  obtain ⟨m,n,i,j,r,s⟩ := hv
  simp only [abs_le,ticks,plain] at a b c d e k m n i j r s
  constructor <;> simp only [pair,away,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,
    smul_eq_mul,mem_Icc,abs_le]
  · constructor <;> linarith only [a,c]
  · constructor <;> linarith only [b,d]
  · constructor <;> linarith only [e,k]
  · constructor <;> linarith only [a,c]
  · constructor <;> linarith only [b,d]
  · constructor <;> linarith only [e,k]
  · linarith only [m,i]
  · linarith only [n,j]
  · linarith only [m,i]
  · linarith only [n,j]
  constructor <;> linarith only [r,s]

lemma Enclosure.sufficient (h : Enclosure r plain) : Encloses r := by
  intro Q V D F hp H
  obtain ⟨t,ht,hc,hq,hv⟩ := h hp H
  exact ⟨t,plain_time ht,fun s hs => ⟨(hc s hs).1,
    (hc s hs).2.weaken (le_trans (by norm_num) gap_floor)⟩,locate hq hv⟩

end Early

end Burrau

end ThreeBody.Space
