import IsoPositionsEnergy

/-! A variation fixing the two positions is transverse to the physical velocity. -/
namespace Three.IsoPositions
noncomputable section
open ZPlane LogPole LinePole IsoRatio
variable {E : Type*} [Field E] {c : ℝ →+* E} {e : ℝ}
  {F : E → E} {x y u v R α γ : E} {W : E → E}


variable (m : Motion c e F x y u v R α γ)
  (l : Law W) (k : ∀ t, F t=0 → W t=0) (a : W x=0)
include m l

lemma altitude (z : W (y/x)=0) :
    W y = y/x*W x := by
  have h := prodD l (y/x) x
  rwa [div_mul_cancel₀ _ m.nx,z,zero_mul,zero_add] at h

include k a

lemma nontrivial (z : W (y/x)=0) (q : W (IsoRatio.size α γ x (area x y u v))=1) :
    W u≠0 ∨ W v≠0 := by
  by_contra! h
  have y₀ : W y=0 := by rw [altitude m l z,a,mul_zero]
  have j : W (area x y u v)=0 := by
    rw [area,l.sub,prodD l,prodD l,a,y₀,h.1,h.2]
    ring
  rw [IsoRatio.size,quotient l (mul_ne_zero m.na m.nx),prodD l,k _ m.gm,
    powerD l,j,prodD l,k _ m.ax,a] at q
  simp at q

variable [CharZero E]

lemma perpendicular (r : W R=0) : u*W u+v*W v=0 := by
  have t := k _ (conserved m)
  rw [energy,l.sub,quotient l (by norm_num : (2:E)≠0),LineWall.digit l,
    l.add,powerD l,powerD l,potential,l.add,quotient l m.nx,
    quotient l (mul_ne_zero m.nx m.nr),prodD l,prodD l,k _ m.ax,k _ (m.fixed e),a,r] at t
  norm_num at t
  linear_combination t/2

end
end Three.IsoPositions
