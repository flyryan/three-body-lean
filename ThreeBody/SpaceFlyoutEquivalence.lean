module

public import ThreeBody.SpaceFlyoutSix

/-! # The polynomial test implies permanent collision-free escape -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
open Burrau
namespace Tidal

namespace Detection
variable {M : Masses} {D : Set ℝ} {Q V P Z : Triple3} {f : ℝ → Triple3} {x y w : E}
  {T S U t s a b c d r v B L j : ℝ}

variable {p k g n h R J : ℝ}

lemma boost {x y u w : ℝ} (hp : 0 < p) (hx : x = p*u) (hy : y = p*w) :
    x < y ↔ u < w := by rw [hx,hy,mul_lt_mul_iff_right₀ hp]

lemma boost₂ {x y u w : ℝ} (hp : 0 < p) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hx : x = p*u^2) (hy : y = p*w^2) : x < y ↔ u < w :=
  (boost hp hx hy).trans (sq_lt_sq₀ hu hw)

lemma six_normalized (hp : 0 < p) (hk : 0 < k) (hn : 0 < n) (hh : 0 < h)
    (hL : 0 < L) (hR : 0 < R) (s g J : ℝ) :
    Six p k g n h (h^2*L^2) (p^2*R^2) (p^2*s*R) (J^2) ↔
      0 < s ∧ 2*L < R ∧ 16*n < 3*s^2*R ∧
      32*g^2*L^3 < k*s^2*R^4 ∧
      36*g^2*L^4 < J^2*s^2*R^4 := by
  have hs : 0 < p^2*s*R ↔ 0 < s := by
    rw [mul_pos_iff_of_pos_right hR,mul_pos_iff_of_pos_left (by positivity : 0 < p^2)]
  have hr : 4*p^2*(h^2*L^2) < p^2*R^2*h^2 ↔ 2*L < R :=
    boost₂ (p:=p^2*h^2) (by positivity) (by positivity) hR.le (by ring) (by ring)
  have hv : 256*n^2*p^6*(p^2*R^2) < 9*(p^2*s*R)^4 ↔ 16*n < 3*s^2*R :=
    boost₂ (p:=p^8*R^2) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  have hw : 1024*g^4*p^12*(h^2*L^2)^3 < k^2*(p^2*s*R)^4*(p^2*R^2)^2*h^6 ↔
      32*g^2*L^3 < k*s^2*R^4 :=
    boost₂ (p:=p^12*h^6) (by positivity) (by positivity) (by positivity) (by ring) (by ring)
  have ht : 36*g^2*p^6*(h^2*L^2)^2 < J^2*(p^2*s*R)^2*(p^2*R^2)*h^4 ↔
      36*g^2*L^4 < J^2*s^2*R^4 :=
    boost (p:=p^6*h^4) (by positivity) (by ring) (by ring)
  constructor
  · intro hx
    exact ⟨hs.mp hx.outward,hr.mp hx.distance,hv.mp hx.radial,hw.mp hx.work,ht.mp hx.torque⟩
  rintro ⟨a,b,c,d,e⟩
  exact ⟨hh,hs.mpr a,hr.mpr b,hv.mpr c,hw.mpr d,ht.mpr e⟩

theorem test_iff_guard : Test M P Z ↔ Guard M P Z := by
  by_cases hc : 0 < binding M P Z ∧ 0 < innerRadius P ∧ 0 < outerRadius M P
  · obtain ⟨hb,hx,hy⟩ := hc
    rw [test_eq,length_square hb,six_normalized (add_pos M.h₂ M.h₃) (gm_pos M)
      (positive_gravity M) hb (length_pos hx hb) hy]
    constructor
    · rintro ⟨a,b,c,d,e⟩
      exact ⟨hx,hb,b,a,c,d,e⟩
    intro h
    exact ⟨h.outward,h.distance,h.kinetic,h.work,h.torque⟩
  exact iff_of_false (fun h => hc ⟨(test_eq.mp h).binding,h.inner,h.outer⟩)
    (fun h => hc ⟨h.bound,h.regular,h.far⟩)

lemma Test.check (h : Test M P Z) : ∃ b : Bounds M, b.Check P Z :=
  ⟨_,(test_iff_guard.mp h).passes⟩

theorem Test.future (h : Test M (f t) (deriv f t)) (ht : t ∈ D)
    (H : MaximalFlight M Q V D f) : ∃ b : Bounds M, b.Future f D t :=
  ⟨_,(test_iff_guard.mp h).passes.future ht H⟩

theorem Test.exists (h : Test M Q V) :
    ∃ D f, ∃ b : Bounds M, MaximalFlight M Q V D f ∧ b.Future f D 0 := by
  obtain ⟨b,hb⟩ := h.check
  obtain ⟨D,f,H,hf⟩ := hb.exists
  exact ⟨D,f,b,H,hf⟩

end Detection

end Tidal

end ThreeBody.Space
