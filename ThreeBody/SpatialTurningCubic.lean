module

public import ThreeBody.SpatialTurningTwentyFour

/-! # The residual cubic when both constant terms vanish -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact
open Polynomial
namespace Turning

variable {l c d e k f g r : ℝ}

lemma Limits.pull {α β : Type*} {P : α → Prop} {Q : β → Prop} {m : ℕ} (h : Limits P m)
    (u : β → α) (hu : ∀ x, Q x → P (u x))
    (hj : ∀ x y, Q x → Q y → u x=u y → x=y) : Limits Q m := by
  obtain ⟨s,hs,he⟩ := h
  refine Limits.of_finite_tests (fun S hS => ?_)
  exact (Finset.card_le_card_of_injOn u (fun x hx => he _ (hu x (hS x hx)))
    (fun x hx y hy => hj x y (hS x hx) (hS y hy))).trans hs

namespace Zero

def residual (l f g x : ℝ) :=
  4*(-84*l*x^2+9*f)^3+g^2*(81*28^3*(1-x)^2*x^3)

lemma ratio (h : Candidate l 0 0 e 0 f g r) {x : ℝ} (hx : x=r/g) :
    0<x ∧ x<1 ∧ p l f (e^2) x=0 ∧ residual l f g x=0 := by
  have hg := h.hr.trans h.hg
  have hr : r=g*x := by rw [hx,mul_div_cancel₀ _ hg.ne']
  refine ⟨hx.symm ▸ div_pos h.hr hg,hx.symm ▸ (div_lt_one hg).mpr h.hg,?_,?_⟩
  · have he := first h
    rw [hr] at he
    apply mul_left_cancel₀ (pow_ne_zero 3 hg.ne')
    unfold small p at he
    unfold p
    linear_combination he
  have he := second h
  rw [hr] at he
  apply mul_left_cancel₀ (pow_ne_zero 6 hg.ne')
  unfold large q at he
  unfold residual
  linear_combination he

lemma pin {x u v : ℝ} (hx : 0<x) (hy : x<1) (hu : 0<u) (hv : 0<v)
    (ha : residual l f u x=0) (hb : residual l f v x=0) : u=v := by
  have hz : 0<1-x := by linarith
  have hp : 0<81*28^3*(1-x)^2*x^3 := by positivity
  unfold residual at ha hb
  have he : u^2=v^2 := by
    apply mul_right_cancel₀ hp.ne'
    linear_combination ha-hb
  nlinarith

theorem singular (hl : l≠0) (e f : ℝ) :
    Limits (fun z : ℝ × ℝ => Candidate l 0 0 e 0 f z.1 z.2) 3 := by
  have hd := degree_p hl f (e^2)
  have hn : p (C l) (C f) (C (e^2)) X ≠ 0 := fun h => by rw [h,natDegree_zero] at hd; contradiction
  have he : Limits (fun x : ℝ => p l f (e^2) x=0) 3 := by
    apply Limits.of_roots hn hd.le
    intro x hx
    simpa [p] using hx
  apply he.pull (fun z => z.2/z.1)
  · exact fun _ h => (ratio h rfl).2.2.1
  rintro ⟨u,x⟩ ⟨v,y⟩ h₁ h₂ (hxy : x/u=y/v)
  have hu : 0<u := h₁.hr.trans h₁.hg
  have hv : 0<v := h₂.hr.trans h₂.hg
  obtain ⟨hp,hq,_,hr⟩ := ratio h₁ (x:=x/u) rfl
  have huv := pin hp hq hu hv hr (ratio h₂ hxy).2.2.2
  subst v
  exact Prod.ext rfl ((div_left_inj₀ hu.ne').mp hxy)

end Zero

end Turning
end ThreeBody.Space.Tidal.LongRange.Impact
