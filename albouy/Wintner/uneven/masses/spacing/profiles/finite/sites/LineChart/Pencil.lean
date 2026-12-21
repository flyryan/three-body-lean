module

public import LineChart.Inverse

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


/-! Eliminate the ratio of the two central parameters by the
first-moment test. The combination has no denominator. -/

def Y (t : ℝ) := EqualStep.shape 1 t
def W := EqualStep.shape 0 1

namespace Frame

variable (F : Frame)
def seed (m : List4 ℝ) (t : ℝ) : Axes :=
  ⟨m,F.u,F.v,1,t,0,1,0,F.first,F.last,by simp⟩

lemma distinct : Function.Injective F.X :=
  (F.seed 0 0).separate.injective

def low (b : List4 ℝ) := Axes.rest F.u 2 b
def high (b : List4 ℝ) := Axes.rest F.v 3 b
def out (t : ℝ) (b : List4 ℝ) := F.high b-t*F.low b

lemma out_linear (t a b : ℝ) (r s : List4 ℝ) :
    F.out t (fun i=> a*r i+b*s i)=a*F.out t r+b*F.out t s := by
  unfold out high low Axes.rest Axes.lead
  ring

lemma out_const {m : List4 ℝ} {l : ℝ} (h : Balanced m F.u F.v l) (t : ℝ) :
    F.out t (LineGuard.pull F.u F.v m)=0 := by
  have a:=h 1
  have b:=h 2
  have c:=h 3
  simp only [sites,Matrix.cons_val] at a b c
  unfold out low high Axes.rest Axes.lead
  linear_combination c-t*b+(t*F.u-F.v)/2*a

def firstTest (m : List4 ℝ) (t : ℝ) :=
  F.out t (Strait.moment m F.X (Y t) 1)

lemma first_eq (m : List4 ℝ) (t : ℝ) :
    F.firstTest m t=1/2 * LineGuard.bend F.X (Y t) (gravity m F.X) := by
  let A:=F.seed m t
  have r : (Strait.moment m F.X (Y t) 1)=Strait.mean m F.X (Beam.rel F.X (Y t)) := by
    simp only [Strait.moment,pow_one]
  have p : A.det=1:=by simp [A,seed,Axes.det]
  have k (b : List4 ℝ) : A.column b .third=F.out t b := by
    simp [out,high,low,Axes.column,A,seed,LineJet.triple,Axes.det]
  rw [firstTest,r,← k]
  change A.column (Strait.mean A.mass A.X (Beam.rel A.X A.T)) .third=_
  rw [← A.read_linear,A.cofactor,p,mul_one]
  rfl

lemma second_eq (m : List4 ℝ) (t : ℝ) :
    F.out t (Strait.moment m F.X (Y t) 2) = LineBasis.angle m F.u F.v t/2 := by
  rw [LineBasis.angle,defect,bracket_eq]
  simp only [X,sites,Y,EqualStep.shape,Matrix.cons_val,out,low,high,Axes.rest,Axes.lead]
  ring

lemma mean_linear {ι : Type} [Fintype ι] (X m n : ι→ℝ) (r s : ℝ) (f : ι→ι→ℝ) :
    Strait.mean (fun i=> r*m i+s*n i) X f =
      fun i=> r*Strait.mean m X f i+s*Strait.mean n X f i := by
  funext i
  simp only [Strait.mean,Strait.pull,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

lemma first_linear (m n : List4 ℝ) (r s t : ℝ) :
    F.firstTest (fun i=>r*m i+s*n i) t = r*F.firstTest m t+s*F.firstTest n t := by
  simp only [firstTest,Strait.moment,mean_linear F.X m n r s,F.out_linear]

def H (t : ℝ) := -F.firstTest F.C t
def L (t : ℝ) := F.firstTest F.B t
def N (t : ℝ) : List4 ℝ := fun i=>F.H t*F.B i+F.L t*F.C i

lemma balanced_N (t : ℝ) : Balanced (F.N t) F.u F.v (F.L t) :=
  F.central _ _

lemma first_N (t : ℝ) : F.firstTest (F.N t) t=0 := by
  unfold N
  rw [first_linear,H,L]
  ring

/-- The two equations have no common finite zero. This is checked
at a specialization, separately from the real moment estimates. -/
def Regular : Prop := ∀ t, F.L t=0 → F.H t≠0

lemma proportional (r : F.Regular) {m : List4 ℝ} {l t : ℝ}
    (h : Balanced m F.u F.v l) (a : admits m F.u F.v t) (b : l≠0) :
    ∃ k : ℝ, k≠0 ∧ l=k*F.L t ∧ m=k • F.N t := by
  obtain ⟨w,e⟩:=F.recover h
  have z : F.firstTest m t=0 := by
    rw [first_eq]
    exact mul_eq_zero_of_right _ a
  rw [e,first_linear] at z
  have j : w*F.L t=l*F.H t := by unfold L H;linear_combination z
  have f : F.L t≠0:=by
    intro c
    rw [c,mul_zero] at j
    exact mul_ne_zero b (r t c) j.symm
  refine ⟨l/F.L t,div_ne_zero b f,by field_simp,?_⟩
  funext i
  rw [e,Pi.smul_apply,smul_eq_mul,N]
  field_simp
  linear_combination F.B i*j

end Frame

end

end LineChart
