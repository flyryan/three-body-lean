module

public import ThreeBody.SpatialTurningSeparate

/-! # Full degree and coprimality in one specialization -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

namespace Shape

def const (x : ℝ) : ℝ[X][X] := C (C x)
def P (l c d e k f : ℝ) := Shape.fst (const l) (const c) (const d) (const e)
    (const k) (const f) (C X) X
def Q (l c d e k f : ℝ) := Shape.snd (const l) (const c) (const d) (const e)
    (const k) (const f) (C X) X

lemma p_at (l c d e k f g r : ℝ) :
    (atParam (P l c d e k f) g).eval r=Shape.fst l c d e k f g r := by
  simp [atParam,P,Shape.fst,const,quad,oct]

lemma q_at (l c d e k f g r : ℝ) :
    (atParam (Q l c d e k f) g).eval r=Shape.snd l c d e k f g r := by
  simp [atParam,Q,Shape.snd,const,blend,U,V,quad,oct,mix]

lemma p_zero (l c d e k f : ℝ) :
    atParam (P l c d e k f) 0=C l*oct (C c) X*quad (C c) X := by
  simp [atParam,P,Shape.fst,const,quad,oct]

lemma q_zero (l c d e k f : ℝ) :
    atParam (Q l c d e k f) 0=
      4*X^3*(7*(4*C l*oct (C c) X)+4*X*(3*C l*quad (C c) X))^3 := by
  simp [atParam,Q,Shape.snd,const,blend,U,V,quad,oct,mix]

lemma coprime (hl : l≠0) (hc : c≠0) (d e k f : ℝ) :
    IsCoprime (atParam (P l c d e k f) 0) (atParam (Q l c d e k f) 0) := by
  rw [p_zero,q_zero,isCoprime_iff_aeval_ne_zero]
  intro A _ _ _ r
  let : CharZero A := Algebra.charZero_of_charZero ℝ A
  have hl' := (map_ne_zero_iff _ (algebraMap ℝ A).injective).mpr hl
  have hc' := (map_ne_zero_iff _ (algebraMap ℝ A).injective).mpr hc
  apply or_iff_not_imp_left.mpr
  intro hp hq
  have hp := not_not.mp hp
  apply no_zero (v:=r) hc' hl'
  · simpa only [oct,quad,map_mul,map_pow,map_add,map_sub,map_ofNat,aeval_X,aeval_C] using hp
  simpa only [oct,quad,map_mul,map_pow,map_add,map_sub,map_ofNat,aeval_X,aeval_C] using hq

lemma p_deg (hl : l≠0) (c d e k f : ℝ) :
    (atParam (P l c d e k f) 0).natDegree=5 := by
  rw [p_zero,oct,quad]
  compute_degree!

lemma q_deg (hl : l≠0) (c d e k f : ℝ) :
    (atParam (Q l c d e k f) 0).natDegree=12 := by
  rw [q_zero,oct,quad]
  compute_degree!
  ring_nf
  simp [hl]

end Shape

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
