module

public import LineGauge.Monomial

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Rows
variable {r : ℝ} {b : Bool} {e p d : ℝ} {m Z : List4} {s : Data}

lemma position (hr : 0<r) (t : Trace m (x r) (p • x r+d • chart b e) Z s)
    (f : d=moment m r b e 1 0 .third) :
    project r b e Z =
      triple (d*moment m r b e 1 0 .first-p) (d*moment m r b e 1 0 .second) (d^2) := by
  rw [axis_coord hr t]
  funext c
  cases c <;> simp [triple,←f] <;> ring

lemma elevation {a v : ℝ} (hr : 0<r)
    (z : project r b e Z=triple a (d*v) (d^2))
    {i j : Label} (u : i≠j) :
    rel (x r) Z i j = a+v*(d*rel (x r) (chart b e) i j)+
      d^2*rel (x r) (rest b) i j := by
  have q:=distinguish hr u
  have l:=reconstruct r b e Z
  rw [z] at l
  have h : Z j-Z i=pack r b e (triple a (d*v) (d^2)) j -
                      pack r b e (triple a (d*v) (d^2)) i := by rw [l];simp
  simp only [rel,h,pack,mix,triple]
  field_simp
  ring

lemma transform {a v : ℝ} (hr : 0<r) (p : ℝ)
    (z : project r b e Z=triple a (d*v) (d^2)) (i j : ℕ) :
    response m (x r) (p • x r+d • chart b e) Z (fun u w=>u^i*w^j) =
      response m (x r) (chart b e) (rest b) (term p d a v i j 0 0) := by
  funext k
  simp only [response,mean]
  apply Finset.sum_congr rfl
  intro l _
  by_cases h : k=l
  · subst l;simp [Strait.pull]
  rw [ratio hr p d h,elevation hr z h]
  simp [term]

lemma solve {d p a v : ℝ} {u y : Row ℝ} (nd : d≠0)
    (c : Model.push d y=u .first • triple 1 0 0 + u .second • triple p d 0 +
      u .third • triple a (d*v) (d^2)) : u = Model.unpack p a v y := by
  have c₁:=congrFun c .first
  have c₂:=congrFun c .second
  have c₃:=congrFun c .third
  simp only [Model.push,triple,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_zero,mul_one,
    zero_add,add_zero] at c₁ c₂ c₃
  have w : u .third=y .third := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nd)
    linear_combination -c₃
  have k : u .second=y .second - v*y .third := by
    apply mul_left_cancel₀ nd
    linear_combination -c₂ - d*v*w
  funext j
  cases j with
  | third => exact w
  | second => exact k
  | first =>
    simp only [Model.unpack,triple]
    rw [k,w] at c₁
    linear_combination -c₁
end Rows

end
end LineGauge
