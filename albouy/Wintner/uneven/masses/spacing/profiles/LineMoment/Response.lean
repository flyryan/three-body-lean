module

public import LineMoment.Coordinates

@[expose] public section
noncomputable section
namespace LineMoment
open Four
open scoped Matrix Classical
variable {u v p q : ℝ} {m X Y Z : Label → ℝ}
open Beam Strait
variable {d t a b : ℝ} {w : Label→ℝ}

/-- Test an arbitrary function on the slopes. -/
def response (m X Y : Label→ℝ) (f : ℝ→ℝ) : Label→ℝ :=
  mean m X (fun i j=>f (rel X Y i j))

def radial (m X Y : Label→ℝ) (f : ℝ→ℝ) (i j : Label) :=
  pull m X i j*f (rel X Y i j)

lemma self (m X Y : Label→ℝ) (f : ℝ→ℝ) (i : Label) : radial m X Y f i i=0 := by
  simp [radial,pull]

lemma scatter (m X Y : Label→ℝ) (f : ℝ→ℝ) (i : Label) :
    response m X Y f i = radial m X Y f i 0 + radial m X Y f i 1 +
      radial m X Y f i 2 + radial m X Y f i 3 := by
  unfold response mean Label
  rw [Fin.sum_univ_four]
  rfl

def sample (t α β s t' r : ℝ) := (r-t-α)*(r-t-β)*tilt s t' (r-t)

lemma directed {i j : Label} {l r : ℝ} (hd : 0<d) (hl : 0<l)
    (x : X j-X i=d*l) (y : Y j-Y i=d*l*(t+r))
    (m w : Label→ℝ) (α β s t' : ℝ) :
    let f:=sample t α β s t'
    d^2*(w i*radial m X Y f i j+w j*radial m X Y f j i) =
      minor m w i j*term s t' α β l r := by
  dsimp only
  have i₀ : X i-X j= -(d*l) := by linear_combination -x
  have j₀ : Y i-Y j= -(d*l*(t+r)) := by linear_combination -y
  have i₁ : rel X Y i j=t+r := by
    rw [rel,y,x,mul_div_cancel_left₀ _ (by positivity : d*l≠0)]
  have j₁ : rel X Y j i=t+r := by
    rw [rel,i₀,j₀,neg_div_neg_eq,mul_div_cancel_left₀ _ (by positivity : d*l≠0)]
  rw [radial,radial,i₁,j₁,pull,pull,x,i₀,abs_neg,abs_of_pos (mul_pos hd hl)]
  simp only [sample,add_sub_cancel_left,term,minor]
  field_simp
  ring

def tests (m X Y : Label→ℝ) := ∀ t α β s t' : ℝ,
  ∃ a b : ℝ, Comb X Y (response m X Y (sample t α β s t')) a b

end LineMoment
