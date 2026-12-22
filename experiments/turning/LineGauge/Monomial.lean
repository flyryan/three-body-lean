module

public import LineGauge.Read

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Rows
variable {r : ℝ} {b : Bool} {e p d : ℝ} {m Z : List4} {s : Data}

def weight (m : List4) (r : ℝ) (b : Bool) (e : ℝ) : Probe →ₗ[ℝ] Row ℝ where
  toFun f:=project r b e (response m (x r) (chart b e) (rest b) f)
  map_add' f g := by
    rw [←map_add]
    congr 1
    funext i
    simp only [response,mean,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c f := by
    change _ = c • _
    rw [←map_smul]
    congr 1
    funext i
    simp only [response,mean,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def term (p d a v : ℝ) (i j k l : ℕ) : Probe := fun u w=>
  (p+d*u)^i*(a+v*(d*u)+d^2*w)^j*(d*u)^k*(d^2*w)^l

lemma eval_term (f : d=moment m r b e 1 0 .third)
    (z : moment m r b e 0 0=triple (-1) 0 0) (p a v : ℝ) (i j k l : ℕ) :
    weight m r b e (term p d a v i j k l) =
      Model.push d (Model.read (moment m r b e) p d a v i j k l) := by
  induction i generalizing k with
  | zero =>
    induction j generalizing k l with
    | zero =>
      rw [Model.read,Model.initial _ d z f.symm]
      have eq : term p d a v 0 0 k l = d^(k+2*l) • (fun u w:ℝ=>u^k*w^l) := by
        funext u w
        simp only [term,Pi.smul_apply,smul_eq_mul,pow_zero,mul_pow,pow_add,pow_mul]
        ring
      rw [eq,map_smul]
      rfl
    | succ j ih =>
      have eq : term p d a v 0 (j+1) k l = a • term p d a v 0 j k l +
          v • term p d a v 0 j (k+1) l + term p d a v 0 j k (l+1) := by
        funext u w
        simp only [term,Pi.smul_apply,smul_eq_mul,Pi.add_apply,pow_succ]
        ring
      rw [eq,map_add,map_add,map_smul,map_smul,ih,ih,ih,Model.read,
        Model.linear,Model.linear,Model.factor,Model.factor]
  | succ i ih =>
    have eq : term p d a v (i+1) j k l = p • term p d a v i j k l +
        term p d a v i j (k+1) l := by
      funext u w
      simp only [term,Pi.smul_apply,smul_eq_mul,Pi.add_apply,pow_succ]
      ring
    rw [eq,map_add,map_smul,ih,ih,Model.read,Model.linear,Model.factor]

end Rows

end
end LineGauge
