module

public import Stern.Balance

@[expose] public section
noncomputable section
namespace Stern
open Set Filter Topology Horizon Brine Jetty
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {e f : Edge} {m s j u v:ℝ}
lemma Fan.twins (h:Fan m s j u v e f) (a:mixed e.path) :
    e.r=f.r ∧ e.m=f.m := by
  have e₁:=h.one.length
  have e₂:=h.two.length
  have e₃:=h.apart
  have e₄:=h.root
  have e₅:=h.one.mass
  have y:=h.balance a
  have z:=h.weights a
  field_simp at y z
  have t:(f.r^3-e.r^3)*(m*s^3+e.m*f.r^3)=0 := by
    linear_combination y+f.r^3*z
  have q:0<m*s^3+e.m*f.r^3:=by positivity
  have c:=sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_right q.ne')
  have w:=h.weights a
  rw [c] at w
  refine ⟨?_,(div_left_inj₀ (by positivity : e.r^3≠0)).mp w⟩
  have k:0<e.r^2+e.r*f.r+f.r^2:=by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show (e.r-f.r)*(e.r^2+e.r*f.r+f.r^2)=0 by
    linarith)).resolve_right k.ne')

lemma Fan.reflected (h:Fan m s j u v e f) (a:mixed e.path) :
    (e.a=f.a ∧ e.b= -f.b) ∨ (e.a= -f.a ∧ e.b=f.b) := by
  have r:=(h.twins a).1
  have z:e.a^2+e.b^2=f.a^2+f.b^2:=by rw [h.one.size,h.two.size,r]
  have u : (e.a^2-f.a^2)*f.r^2=0:=by
    rw [←h.two.size]
    linear_combination (e.a*f.b-e.b*f.a)*h.mirror a + f.a^2*z
  have r₁:=h.two.length
  have p:=sub_eq_zero.mp ((mul_eq_zero.mp u).resolve_right (by positivity))
  have k : e.a ≠ 0 := left_ne_zero_of_mul (h.along a).1
  have g:=h.mirror a
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp p with w|w
  · left;refine ⟨w,?_⟩
    rw [←w] at g
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show e.a*(e.b- -f.b)=0 by linarith)).resolve_left k)
  · right;refine ⟨w,?_⟩
    rw [show f.a= -e.a by linarith] at g
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show e.a*(e.b-f.b)=0 by linarith)).resolve_left k)

theorem Fan.diagram (h:Fan m s j u v e f) :
    e.r=f.r ∧ (e.r=s ∨ (e.m=f.m ∧ v=0 ∧
      ((e.a=f.a ∧ e.b= -f.b) ∨ (e.a= -f.a ∧ e.b=f.b)))) := by
  by_cases p:mixed e.path
  · exact ⟨(h.twins p).1,.inr ⟨(h.twins p).2,h.skew p,h.reflected p⟩⟩
  have z:=h.circle.mp p
  by_cases r:mixed f.path
  · exact (p ((h.flip.matching r).1 ▸ r)).elim
  exact ⟨(h.flip.circle.mp r).trans z.symm,.inl (h.flip.circle.mp r)⟩

end Stern
