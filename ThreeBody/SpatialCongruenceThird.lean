module

public import ThreeBody.SpatialCongruenceEqual

/-! # Order three suffices in the plane -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}


lemma symmetric {h u v w p q r d e : ℝ} (hp : h ≠ 0) (hd : d ≠ e)
    (f : FlatLaw h h h u v w d p q r) (g : FlatLaw h h h u v w e p q r) :
    u = v ∧ v = w ∧ p = q ∧ q = r := by
  have eqs : d^2 = e^2 := by
    linear_combination (g.1+g.2.1+g.2.2-f.1-f.2.1-f.2.2)/3
  have hl : w=v := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination (f.1-g.1+eqs)/2
  have hr : u=w := by
    apply sub_eq_zero.mp
    apply mul_right_cancel₀ (sub_ne_zero.mpr hd)
    linear_combination (f.2.1-g.2.1+eqs)/2
  subst v u
  have hn : 3*h ≠ 0 := mul_ne_zero (by norm_num) hp
  exact ⟨rfl,rfl,mul_left_cancel₀ hn (f.1.trans f.2.1.symm),
    mul_left_cancel₀ hn (f.2.1.trans f.2.2.symm)⟩

lemma triangular (h : rows P V = rows Q W) (he : Equilateral P) : Equilateral Q := by
  simp only [rows,data,Prod.mk.injEq] at h
  rw [regular_iff] at he ⊢
  rw [←h.1.1,←h.2.1.1,←h.2.2.1]
  exact he

/-- In an equilateral plane, two possible signs of the scalar force all
three position, dilation and velocity rows to be equal. -/
theorem ambiguous (h : Planar P V) (k : Planar Q W)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q)
    (hr : rows P V = rows Q W) (he : Equilateral P) (hd : skew P V ≠ skew Q W) :
    Uniform P V := by
  have f := identity h he ho
  have g := identity k (triangular hr he) hp
  obtain ⟨h₁,h₂⟩ := regular_iff.mp he
  have hn : ⟪a P,a P⟫ ≠ 0 := by
    have ha : a P ≠ 0 := ((ordinary_edges _).mp ho).1
    rw [real_inner_self_eq_norm_sq]
    positivity
  simp only [rows,data,Prod.mk.injEq] at hr
  rcases hr with ⟨⟨aa,av,vv⟩,⟨bb,bw,ww⟩,cc,cw,zz⟩
  unfold Identity at f g
  rw [←aa,←bb,←cc,←av,←bw,←cw,←vv,←ww,←zz] at g
  rw [←h₂,←h₁] at f g
  obtain ⟨hu,hv,hp',hq'⟩ := symmetric hn hd f g
  exact ⟨Prod.ext h₁ (Prod.ext hu hp'),Prod.ext h₂ (Prod.ext hv hq')⟩

/-- Two planar launches, possibly in different planes. Order three always
suffices, even for an equilateral or a collinear start. -/
theorem planar_three (H : MaximalFlight M P V D f) (K : MaximalFlight M Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) (h : Planar P V) (k : Planar Q W) :
    Observations 3 f g ↔ History D F f g := by
  by_cases he : Equilateral P
  · refine ⟨?_,fun hh => hh.tests H 3⟩
    intro hu
    have hh := (observations_iff H K ho hp).mp (fun i hi => hu i (hi.trans (by decide)))
    exact (inputs H K ho hp).mp ⟨hh,or_iff_not_imp_left.mpr (ambiguous h k ho hp hh he)⟩
  exact three H K ho hp he

end ThreeBody.Space.Congruence
