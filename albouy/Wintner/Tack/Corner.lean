module

public import Tack.Model

@[expose] public section
noncomputable section
namespace Tack
open Set Filter Topology Polynomial

open Four Horizon
open scoped Matrix Classical
variable {m X Y Z : Label → ℝ} {a b c d i j : Label} {g h : ℝ}

lemma normalized (e : Edge X Y g a b) (z : Y a=0) :
    (X b-X a)^2*(g^2+1)=g^2*span X Y a b^2 := by
  have t := congrArg (fun x:ℝ=>x^2) e.rev.scale
  simp only [mul_pow,sq_abs,z,sub_zero] at t
  rw [span,z,sub_zero,Real.sq_sqrt (by positivity)]
  linear_combination t

lemma unique_length (e : Edge X Y g a b) (d : Edge X Y g a c)
    (z : Y a=0) (p : 0<g)
    (w : (X b-X a)/span X Y a b^5=(X c-X a)/span X Y a c^5) :
    X b=X c ∧ |Y b|=|Y c| := by
  have t (i : Label) (v : Edge X Y g a i) :
      ((X i-X a)/span X Y a i^5)^2*(g^2+1)*span X Y a i^8=g^2 := by
    have r := v.span_pos
    field_simp
    linear_combination normalized v z
  have h := t b e
  rw [w] at h
  have f : ((X c-X a)/span X Y a c^5)^2*(g^2+1)≠0 := by
    have hi := sub_ne_zero.mpr (d.ne p).symm
    have hd := d.span_pos
    exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hi (pow_ne_zero _ hd.ne'))) (by positivity)
  have u : span X Y a b = span X Y a c :=
    (pow_left_inj₀ e.span_pos.le d.span_pos.le (by decide : (8:ℕ)≠0)).mp
      (mul_left_cancel₀ f (h.trans (t c d).symm))
  rw [u] at w
  have l : X b=X c := by
    have u₀ := d.span_pos
    field_simp at w
    linarith
  have v := e.rev.scale
  rw [z,sub_zero,l,d.rev.scale,z,sub_zero] at v
  exact ⟨l,mul_left_cancel₀ p.ne' v.symm⟩

end Tack
