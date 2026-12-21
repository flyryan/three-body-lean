module

public import LineBasis.Eigen

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineGuard EqualStep


variable {m : Label→ℝ} {u v l a β δ t p g : ℝ}

def defect (m X Y : Label→ℝ) := bracket X Y (Strait.moment m X Y 2)
def angle (m : Label → ℝ) (u v t : ℝ) :=
  defect m (sites u v) (shape 1 t)

def mode (l : ℝ) (s : 2<u) (r : u<v) (z : angle m u v t≠0) : Axes where
  mass := m
  u := u
  v := v
  δ := 1
  t := t
  d := 0
  e := -angle m u v t/2
  rate := l
  left := s
  right := r
  free := by simpa using div_ne_zero (neg_ne_zero.mpr z) (show (2:ℝ)≠0 by norm_num)

lemma mode_fit (s : 2<u) (r : u<v) (z : angle m u v t≠0) (h : Balanced m u v l)
    (j : bend (sites u v) (shape 1 t) (gravity m (sites u v))=0) :
    (mode l s r z).Fit := by
  let A:=mode l s r z
  refine ⟨Axes.central h,?_,?_⟩
  · change A.sample 1 0 .third=0
    rw [A.sample1,A.cofactor]
    change _ * bend (sites u v) (shape 1 t) (gravity m (sites u v))=0
    rw [j,mul_zero]
  change A.sample 2 0 .third= -1
  have d : A.sample 2 0=A.column (Strait.moment m A.X A.T 2) := by
    simp only [Axes.sample,Strait.moment,pow_zero,mul_one]
    rfl
  rw [d,A.cofactor]
  have e : A.det= -angle m u v t/2:=by simp [Axes.det,A,mode]
  rw [e]
  change 1/(2 * (-angle m u v t/2))*angle m u v t= -1
  field_simp

lemma normalize (h : 4*β^2=1) (j : δ≠0) : (β*δ)≠0 := by
  apply mul_ne_zero _ j
  intro r
  rw [r] at h
  norm_num at h

end LineBasis
