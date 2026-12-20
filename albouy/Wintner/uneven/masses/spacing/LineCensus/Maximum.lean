module

public import Four.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Set Filter Topology
open scoped Matrix Classical

variable {ι : Type} [Fintype ι] {m X Y : ι→ℝ} {a b c κ δ : ℝ}

/-- Signed attraction on the line. The self-term is zero. -/
def radial (s : ℝ) := s / |s|^3

def draw (m X : ι→ℝ) (i : ι) : ℝ := ∑ j,m j * radial (X j-X i)

def Chamber (X Y : ι→ℝ) : Prop := ∀ i j,X i<X j ↔ Y i<Y j

lemma radial_pos (h : 0<a) : radial a = 1/a^2 := by
  unfold radial
  rw [abs_of_pos h]
  field_simp

lemma radial_neg (a : ℝ) : radial (-a)= -radial a := by simp [radial,neg_div]

lemma radial_reverse (h : a≤b) (s : 0<a ↔ 0<b) (t : a<0 ↔ b<0) :
    radial b≤radial a := by
  rcases lt_trichotomy 0 a with k|k|k
  · rw [radial_pos k,radial_pos (s.mp k)]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ k.le h 2)
  · have h₁ : b=0:=by grind
    rw [←k,h₁]
  have f := t.mp k
  rw [←neg_le_neg_iff,←radial_neg,←radial_neg,
    radial_pos (neg_pos.mpr k),radial_pos (neg_pos.mpr f)]
  exact one_div_le_one_div_of_le (sq_pos_of_pos (neg_pos.mpr f)) (pow_le_pow_left₀ (by linarith) (neg_le_neg h) 2)

lemma draw_reverse (p : ∀ i,0<m i) (s : Chamber X Y)
    {i : ι} (h : ∀ j,X j-Y j≤X i-Y i) : draw m Y i ≤ draw m X i := by
  refine Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (radial_reverse
    (by linarith [h j]) ?_ ?_) (p _).le
  · rw [sub_pos,sub_pos]; exact s i j
  · rw [sub_neg,sub_neg]; exact s j i

/-- Residual of the central-configuration equations with a prescribed
positive attraction coefficient and common offset. -/
def defect (m X : ι→ℝ) (κ : ℝ) (i : ι) := draw m X i+κ*X i

theorem compare (p : ∀ i,0<m i) (s : Chamber X Y) (u : 0<κ)
    (h : ∀ i,defect m X κ i-defect m Y κ i≤δ) (j : ι) :
    κ*(X j-Y j)≤δ := by
  obtain ⟨i,_,k⟩:= Finset.exists_max_image Finset.univ (fun i=>X i-Y i)
    (show (Finset.univ : Finset ι).Nonempty from ⟨j,Finset.mem_univ _⟩)
  have f : ∀ t,X t-Y t ≤ X i-Y i:=fun t=>k t (Finset.mem_univ _)
  apply (mul_le_mul_of_nonneg_left (f j) u.le).trans
  have b:=h i
  unfold defect at b
  linarith [draw_reverse p s f]

theorem enclosure (p : ∀ i,0<m i) (s : Chamber X Y) (u : 0<κ)
    (h : ∀ i,|defect m X κ i-defect m Y κ i|≤δ) (j : ι) :
    |X j-Y j| ≤ δ/κ := by
  rw [le_div_iff₀ u,mul_comm,←abs_of_pos u,←abs_mul,abs_le]
  have f : Chamber Y X := fun i k=>(s i k).symm
  constructor
  · have k:=compare p f u (δ:=δ) (fun i=>by linarith [(abs_le.mp (h i)).1]) j
    linarith
  exact compare p s u (fun i=>(abs_le.mp (h i)).2) j

end LineCensus
