module

public import ThreeBody.SpaceFlyoutSigns

/-! # A polynomial detector using computable real numbers -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau Arithmetic
namespace Enclosures
namespace Detect

local infixl:70 " *ₙ " => Number.times
local infixl:65 " +ₙ " => Number.plus
local infixl:65 " -ₙ " => Number.minus

def sqN (x : Number) := x *ₙ x

@[simp] lemma val_square (x : Number) : (sqN x).val = x.val^2 := by
  simp only [sqN,Number.val_times,pow_two]

/-- Positive means that the lower endpoint is above zero. Taking the
differences first lets all six tests use that one comparison. -/
def differences (p k g n h u V D J : Number) : Scores :=
  let d₂ := sqN D
  let d₄ := sqN d₂
  let h₂ := sqN h
  let h₄ := sqN h₂
  let u₂ := sqN u
  let p₂ := sqN p
  let p₆ := sqN p₂ *ₙ p₂
  let g₂ := sqN g
  ⟨h,D,
   V *ₙ h₂ -ₙ known 4 *ₙ p₂ *ₙ u,
   known 9 *ₙ d₄ -ₙ known 256 *ₙ sqN n *ₙ p₆ *ₙ V,
   sqN k *ₙ d₄ *ₙ sqN V *ₙ h₄ *ₙ h₂ -ₙ
     known 1024 *ₙ sqN g₂ *ₙ sqN p₆ *ₙ u₂ *ₙ u,
   J *ₙ d₂ *ₙ V *ₙ h₄ -ₙ known 36 *ₙ g₂ *ₙ p₆ *ₙ u₂⟩

private theorem six_iff {p k g n h u V D J : ℝ} :
    Tidal.Detection.Six p k g n h u V D J ↔
      0 < h ∧ 0 < D ∧ 4*p^2*u < V*h^2 ∧ 256*n^2*p^6*V < 9*D^4 ∧
      1024*g^4*p^12*u^3 < k^2*D^4*V^2*h^6 ∧ 36*g^2*p^6*u^2 < J*D^2*V*h^4 := by
  constructor
  · exact fun x => ⟨x.binding,x.outward,x.distance,x.radial,x.work,x.torque⟩
  · rintro ⟨a,b,c,d,e,f⟩
    exact ⟨a,b,c,d,e,f⟩

theorem differences_iff (p k g n h u V D J : Number) :
    (differences p k g n h u V D J).Positive ↔
    Tidal.Detection.Six p.val k.val g.val n.val h.val u.val V.val D.val J.val := by
  simp only [differences,Scores.Positive,val_square,Number.val_times,Number.val_minus,
    Number.val_known, Rat.cast_ofNat, sub_pos,six_iff]
  ring_nf

end Detect
end Enclosures

end ThreeBody.Space
