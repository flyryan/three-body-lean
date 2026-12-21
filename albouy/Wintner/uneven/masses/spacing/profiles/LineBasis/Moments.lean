module

public import LineBasis.Profiles
public import LineBridge.Results

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

open Strait LineMoment

lemma quadratic_response (m X Y : Label→ℝ) (t b c : ℝ) :
    response m X Y (LineMoment.sample t b c 1 0) =
      moment m X Y 2 - (2*t+b+c) • moment m X Y 1 +
        ((t+b)*(t+c)) • moment m X Y 0 := by
  funext i
  simp only [response,moment,mean,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold LineMoment.sample LineMoment.tilt
  ring

lemma Axes.flat_tests (A : Axes) (h : Balanced A.mass A.u A.v A.rate)
    (k : bend A.X A.T A.M=0) (z : defect A.mass A.X A.T=0) :
    LinePencil.tests A.mass A.X A.T := by
  let F:=A.view .third
  have c (n : ℕ) : F (moment A.mass A.X A.T n)=A.sample n 0 .third := by
    simp only [Axes.sample,moment,pow_zero,mul_one]
    rfl
  have a₀ : F (moment A.mass A.X A.T 0)=0 := by rw [c,A.central h];rfl
  have a₁ : F (moment A.mass A.X A.T 1)=0 := by
    rw [c,A.sample1,A.cofactor]
    exact mul_eq_zero_of_right _ k
  have a₂ : F (moment A.mass A.X A.T 2)=0 := by
    change A.column _ .third=0
    rw [A.cofactor]
    exact mul_eq_zero_of_right _ z
  intro t b d
  let w:=response A.mass A.X A.T (LineMoment.sample t b d 1 0)
  have e : A.column w .third=0 := by
    change F w=0
    unfold w
    rw [quadratic_response,map_add,map_sub,map_smul,map_smul,a₀,a₁,a₂,smul_zero,smul_zero,
      sub_zero,add_zero]
  refine ⟨A.column w .first,A.column w .second,fun i j=>?_⟩
  change w i-w j=_
  rw [A.edge w,e]
  ring

lemma contracted (h : Balanced m u v l) : LinePencil.contracts m (sites u v) l := by
  have r (i : Label) : moment m (sites u v) 0 0 i=LineGuard.pull u v m i:=by
    simp only [moment,mean,Strait.pull,pow_zero,mul_one]
    rfl
  intro i j
  rw [r,r]
  linear_combination h i-h j

lemma free_unit : LineMoment.notLine (sites u v) (shape 1 t) := by
  rintro ⟨k,h⟩
  have a:=h 1 0
  have b:=h 2 0
  norm_num [sites,shape] at a b
  have e:k=0:=by linarith
  simp [e] at b

end LineBasis
