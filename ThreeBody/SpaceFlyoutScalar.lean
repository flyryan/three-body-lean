module

public import ThreeBody.SpaceFlyoutShort

/-! # Propagation of positive radial energy on its natural domain -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal
namespace Ejection
open Detection (outerRadius innerRadius gravity rho slope height)
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j e k : ℝ}

variable {p q : ℝ → ℝ} {g : ℝ}

/-- A scalar comparison on an arbitrary time domain. The force
comparison and differentiability are needed only where p is positive. -/
structure Law (g : ℝ) (D : Set ℝ) (p q : ℝ → ℝ) : Prop where
  pos : 0 < g
  cont : ∀ t ∈ D, ContinuousAt p t
  motion : ∀ t ∈ D, 0 < p t → HasDerivAt p (q t) t ∧
    ∃ a, HasDerivAt q a t ∧ -(g/p t^2) ≤ a

def reserve (g : ℝ) (p q : ℝ → ℝ) (t : ℝ) := q t^2 - 2*g/p t

/-- No inner speed occurs here. -/
structure Pass (g : ℝ) (p q : ℝ → ℝ) (T : ℝ) : Prop where
  far : 0 < p T
  out : 0 < q T
  fast : 2*g/p T < q T^2

lemma Pass.speed (h : Pass g p q T) :
    ∃ v, 0 < v ∧ v^2 = reserve g p q T := by
  have hg : 0 < reserve g p q T := sub_pos.mpr h.fast
  exact ⟨_,Real.sqrt_pos.mpr hg,Real.sq_sqrt hg.le⟩

lemma Law.rate (h : Law g D p q) (ht : t ∈ D) (hp : 0 < p t) (hq : 0 ≤ q t) :
    ∃ a, HasDerivAt (reserve g p q) a t ∧ 0 ≤ a := by
  obtain ⟨hx,a,hy,ha⟩ := h.motion t ht hp
  refine ⟨2*q t*(a+g/p t^2),?_,mul_nonneg (mul_nonneg two_pos.le hq)
    (neg_le_iff_add_nonneg.mp ha)⟩
  have hz := (hasDerivAt_const t (2*g)).div hx hp.ne'
  convert! (hy.pow 2).sub hz using 1
  norm_num
  ring

lemma Law.during (h : Law g D p q) (i : Pass g p q T)
    (hv : 0 < v) (hr : v^2 ≤ reserve g p q T)
    (ht : T ≤ t) (hd : Icc T t ⊆ D) (hz : ∀ s ∈ Icc T t, 0 < p s) :
    v < q t ∧ v^2 ≤ reserve g p q t := by
  have step (s : ℝ) (hs : s ∈ Icc T t) (hx : ∀ u ∈ Icc T s, 0 ≤ q u) :
      v < q s ∧ v^2 ≤ reserve g p q s := by
    have hr' : v^2 ≤ reserve g p q s := by
      refine hr.trans (increase (p₀ := reserve g p q) hs.1 ?_)
      intro u hu
      have he := Icc_subset_Icc_right hs.2 hu
      exact h.rate (hd he) (hz u he) (hx u hu)
    refine ⟨?_,hr'⟩
    have hi : v^2 < q s^2 := hr'.trans_lt
      (sub_lt_self _ (div_pos (mul_pos two_pos h.pos) (hz _ hs)))
    exact lt_of_not_ge (fun hn => hi.not_ge
      (pow_le_pow_left₀ (hx _ (right_mem_Icc.mpr hs.1)) hn 2))
  apply step t (right_mem_Icc.mpr ht)
  intro s hs
  apply le_of_lt
  apply Bounds.Arc.strict_prefix (q := q) hs.1 i.out.le
  · intro u hx
    have he := Icc_subset_Icc_right hs.2 hx
    obtain ⟨_,_,hy,_⟩ := h.motion u (hd he) (hz u he)
    exact hy.continuousAt
  exact fun u hx hy => hv.trans (step u (Icc_subset_Icc_right hs.2 hx) hy).1

lemma Law.advance (h : Law g D p q) (i : Pass g p q T)
    (hv : 0 < v) (hr : v^2 ≤ reserve g p q T)
    (ht : T ≤ t) (hd : Icc T t ⊆ D) (hz : ∀ s ∈ Icc T t, 0 < p s) :
    p T + v*(t-T) ≤ p t := by
  have hh := increase (p₀:=fun s => p s - v*s) ht fun s hs =>
    ⟨_,(h.motion _ (hd hs) (hz s hs)).1.sub ((hasDerivAt_id' s).const_mul v),
      by
        rw [mul_one]
        have ha : Icc T s ⊆ Icc T t := Icc_subset_Icc_right hs.2
        exact sub_nonneg.mpr (h.during i hv hr hs.1 (ha.trans hd)
          (fun u hu => hz _ (ha hu))).1.le⟩
  linarith only [hh]

theorem Law.forward (h : Law g D p q) (i : Pass g p q T)
    (hv : 0 < v) (hr : v^2 ≤ reserve g p q T)
    (ht : T ≤ t) (hd : Icc T t ⊆ D) :
    p T + v*(t-T) ≤ p t ∧ v < q t ∧ v^2 ≤ reserve g p q t := by
  have hz (s : ℝ) (hs : s ∈ Icc T t) : 0 < p s := by
    have hk := div_pos i.far two_pos
    apply hk.trans
    apply sub_pos.mp
    apply Bounds.Arc.strict_prefix (q := fun u => p u - p T/2) hs.1
      (sub_nonneg.mpr (_root_.half_le_self i.far.le))
    · exact fun u hu => (h.cont u (hd (Icc_subset_Icc_right hs.2 hu))).sub continuousAt_const
    intro u hu hu'
    have huD := (Icc_subset_Icc_right (hu.2.trans hs.2)).trans hd
    have hg := h.advance i hv hr hu.1 huD
      (fun w hw => hk.trans_le (sub_nonneg.mp (hu' w hw)))
    exact sub_pos.mpr ((_root_.half_lt_self i.far).trans_le
      ((le_add_of_nonneg_right (mul_nonneg hv.le (sub_nonneg.mpr hu.1))).trans hg))
  exact ⟨h.advance i hv hr ht hd hz,h.during i hv hr ht hd hz⟩

end Ejection
end Tidal

end ThreeBody.Space
