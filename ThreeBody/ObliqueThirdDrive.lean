module

public import ThreeBody.ObliqueSideChange

/-! # Cubic torque at a variable interior point from exact gravity -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def firstDrive (P : Track) (lam M Z W : ℝ) :=
  3*lam*P.C 0 * Z + P.ε*(3*lam*M/2)*W

def thirdDrive (lam M v z : ℝ) :=
  lam * (-(15/8)*(2*M*z*v+(1+M^2)/2*z^2)) * (2*z*(z*v)+M*z^3)

namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B

variable {v : ℝ} (hv : Tendsto (fun i => (p i).C 0/(p i).ε) L (𝓝 v))
include hv

lemma raw_third (G : Profiles L p lam M) :
    Tendsto (fun i => ((p i).g (x i) * (p i).a (x i)^2 -
      firstDrive (p i) lam M ((p i).a (x i)^2) ((p i).a (x i)^3))/(p i).ε^3)
      L (𝓝 (thirdDrive lam M v z)) := by
  obtain ⟨b₁,b₂,hs,hd,y,l,w,he,hy⟩ := G.site B.thin_pos B.interior
  have hk := B.kernel_change hv hy hs hd he
  have hu := B.outer_lim hy
  have ha := B.a_lim.mul (B.inner_cosine hv)
  have hm := (B.a_lim.pow 3).const_mul M
  have hb := B.angle_tight hv B.interior
  have h₁ := ((hk.mul hu).mul (((hu.const_mul 2).mul ha).add hm)).const_mul lam
  have h₂ := ((hy.mul ((((hu.add_const 1).const_mul 2).mul ha).add hm)).add
    (hb.const_mul 2)).const_mul (3*lam/2)
  have ht := h₁.add h₂
  rw [show lam * (-(15/8)*(2*M*z*v+(1+M^2)/2*z^2)*1 * (2*1*(z*(z*v))+M*z^3)) +
      3*lam/2*(0*(2*(1+1)*(z*(z*v))+M*z^3)+2*0) = thirdDrive lam M v z by
      unfold thirdDrive; ring] at ht
  apply ht.congr'
  filter_upwards [B.thin_pos,he] with i hp hi
  rw [hi.drive,firstDrive]
  field_simp
  ring

lemma third_ratio (G : Profiles L p lam M) :
    Tendsto (fun i => (((p i).g (x i) * (p i).a (x i)^2 -
      firstDrive (p i) lam M ((p i).a (x i)^2) ((p i).a (x i)^3))/(p i).ε^3) *
      sineRatio (p i) (x i)) L (𝓝 (thirdDrive lam M v z)) := by
  have ht := (B.raw_third hv G).mul B.ratio_lim
  by_cases hz : z = 0
  · simpa only [hz,thirdDrive,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero] using ht
  rwa [(B.at_positive hz).2.1,mul_one] at ht

end Pin

end ThreeBody.Release.Oblique
