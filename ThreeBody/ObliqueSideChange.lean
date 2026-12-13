module

public import ThreeBody.ObliqueDivided
public import ThreeBody.ObliqueTight

/-! # Second-order changes of both outer sides at any observation time -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology

namespace ThreeBody.Release.Oblique
variable {P : Track} {s lam K Tmax c d t : ℝ}

def sideTerm (b z v : ℝ) := 2*b*z*v + b^2*z^2

namespace Pin
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M z r h q : ℝ}
variable (B : Pin L p x s lam K Tmax M c z r h q)
include B


variable {v : ℝ} {y l w : ι → ℝ} {b₁ b₂ : ℝ}
variable (hv : Tendsto (fun i => (p i).C 0/(p i).ε) L (𝓝 v))
include hv

lemma inner_cosine : Tendsto (fun i => (p i).a (x i) * ((p i).C (x i)/(p i).ε))
    L (𝓝 (z*v)) := by
  have ht := B.cos_err.add (B.a_lim.mul hv)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with i
  ring

omit hv in
lemma outer_lim (hy : Tendsto (fun i => (y i - 1)/(p i).ε^2) L (𝓝 0)) :
    Tendsto y L (𝓝 1) := by
  have ht := (hy.mul (B.thin.pow 2)).add_const 1
  rw [zero_mul,zero_add] at ht
  apply ht.congr'
  filter_upwards [B.thin_pos] with i h
  rw [div_mul_cancel₀ _ (sq_pos_of_pos h).ne',sub_add_cancel]

lemma side_change (hy : Tendsto (fun i => (y i - 1)/(p i).ε^2) L (𝓝 0))
    (b : ℝ) (he : ∀ᶠ i in L, l i^2 = sideSquare (p i) (x i) (y i) b) :
    Tendsto (fun i => (l i^2 - 1)/(p i).ε^2) L (𝓝 (sideTerm b z v)) := by
  have hu := B.outer_lim hy
  have ht := (hy.mul (hu.add_const 1)).add
    (((hu.const_mul (2*b)).mul (B.inner_cosine hv)).add ((B.a_lim.pow 2).const_mul (b^2)))
  rw [show 0*(1+1)+(2*b*1*(z*v)+b^2*z^2) = sideTerm b z v by unfold sideTerm; ring] at ht
  apply ht.congr'
  filter_upwards [B.thin_pos,he] with i h hi
  rw [hi,sideSquare]
  field_simp
  ring

lemma kernel_change (hy : Tendsto (fun i => (y i - 1)/(p i).ε^2) L (𝓝 0))
    (hs : b₁+b₂=M) (hd : b₁-b₂=1)
    (he : ∀ᶠ i in L, Profile (p i) lam M b₁ b₂ (x i) (y i) (l i) (w i)) :
    Tendsto (fun i => (cubeSlope (l i) (w i) - 3/2)/(p i).ε^2)
      L (𝓝 (-(15/8)*(2*M*z*v + (1+M^2)/2*z^2))) := by
  have h₁ := B.side_change hv hy b₁ (he.mono fun _ h => h.lsq)
  have h₂ := B.side_change hv hy b₂ (he.mono fun _ h => h.rsq)
  have ht := Profile.slope_change B.thin B.thin_pos
    (he.mono fun _ h => h.left) (he.mono fun _ h => h.right) h₁ h₂
  have hh : sideTerm b₁ z v + sideTerm b₂ z v = 2*M*z*v+(1+M^2)/2*z^2 := by
    unfold sideTerm
    rw [← hs]
    linear_combination z^2/2 * (b₁-b₂+1) * hd
  rwa [hh] at ht

end Pin

namespace Profiles
variable {ι : Type*} {L : Filter ι} {p : ι → Track} {x : ι → ℝ} {M : ℝ}
variable (G : Profiles L p lam M)
include G

lemma site (hp : ∀ᶠ i in L, 0 < (p i).ε) (hx : ∀ᶠ i in L, x i ∈ Ioo 0 (p i).T) :
    ∃ b₁ b₂ : ℝ, b₁+b₂=M ∧ b₁-b₂=1 ∧ ∃ y l w : ι → ℝ,
    (∀ᶠ i in L, Profile (p i) lam M b₁ b₂ (x i) (y i) (l i) (w i)) ∧
    Tendsto (fun i => (y i - 1)/(p i).ε^2) L (𝓝 0) := by
  obtain ⟨b₁,b₂,hs,hd,y,l,r,hk,hy⟩ := G
  refine ⟨b₁,b₂,hs,hd,fun i => y i (x i),fun i => l i (x i),fun i => r i (x i),?_,?_⟩
  · filter_upwards [hk,hx] with i h ht
    exact h _ ht
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hy _ (half_pos hδ),hx,hp] with i h ht he
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (sq_pos_of_pos he)]
  exact ((div_le_iff₀ (sq_pos_of_pos he)).mpr (h _ ht)).trans_lt (half_lt_self hδ)

end Profiles

end ThreeBody.Release.Oblique
