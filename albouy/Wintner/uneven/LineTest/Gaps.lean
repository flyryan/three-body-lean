module

public import StepTest.Verdict
public import LineGuard.Labels

@[expose] public section
namespace LineTest
open Set Filter Topology Horizon Tilt Four Compass Survey LineGuard
open scoped Matrix
variable {x : Input} {f : Label→Label} {u : Row Label ℝ} {G l : ℝ}
  {a b c d : ℚ} {I : Set ℝ} {q v : ℝ→Row Label ℝ}

/-- In units where the first pair has coordinates 0, 2. -/
def coordinate (x : Input) (f : Label→Label) (i : Label) :=
  1 + (x.data (f i) (f 0)-x.data (f i) (f 1))/x.data (f 1) (f 0)

def lengths (x : Input) (f : Label→Label) (a b : ℚ) : Bool :=
  decide (∀ i j, x.data (f i) (f j) =
    ((sites a b i-sites a b j)/2)^2*x.data (f 1) (f 0))

lemma lengths_ok (w : edge u=x.squares) (h : lengths x f a b=true) (i j : Label) :
    edge (u ∘ f) i j =
      ((sites (a:ℝ) (b:ℝ) i-sites (a:ℝ) (b:ℝ) j)/2)^2*edge (u ∘ f) 1 0 := by
  have e (k l : Label) : edge (u ∘ f) k l=(x.data (f k) (f l):ℝ) := by
    change edge u (f k) (f l)=_
    rw [w];rfl
  have s (k : Label) : ((sites a b k:ℚ):ℝ)=sites (a:ℝ) (b:ℝ) k := by
    fin_cases k <;> norm_num [sites]
  rw [e,e,of_decide_eq_true h i j]
  push_cast
  rw [s,s]

lemma aligned (w : edge u=x.squares) (h : lengths x f a b=true) :
    InOrder (u ∘ f) (a:ℝ) (b:ℝ) := by
  intro i
  have p:=lengths_ok w h i 0
  have q:=lengths_ok w h i 1
  rw [show sites (a:ℝ) (b:ℝ) 0=0 from rfl,sub_zero] at p
  rw [show sites (a:ℝ) (b:ℝ) 1=2 from rfl] at q
  unfold edge at p q
  let g:=u ∘ f
  rw [show g i-g 1=(g i-g 0)-(g 1-g 0) from by abel,StepTest.square] at q
  apply sub_eq_zero.mp
  apply Tilt.dot_eq_zero
  rw [StepTest.square,smul_dotProduct,dotProduct_smul,dotProduct_smul]
  simp only [smul_eq_mul]
  linear_combination (1-sites (a:ℝ) (b:ℝ) i/2)*p + (sites (a:ℝ) (b:ℝ) i/2)*q

end LineTest
