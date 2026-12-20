module

public import ParabolicEscape.Provisional

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix

/-- Entries are inner distance, axial positions of o and j, and
    two transverse coordinates of j. The other single is its half-turn. -/
def rays : Chart := ![0,0,1,√2,0]
def offset : Chart := ![0,0,0,0,1]
def split (a b K:ℝ) : Chart := ![K,-b*K/(a+b),0,0,0]
def pairForce (a b:ℝ) : Chart := ![-(a+b),b,0,0,0]

def near (x:Chart) := x 2-x 1
def far (x:Chart) := near x - x 0
def invCube (u v w:ℝ) := (Real.sqrt (u^2+v^2+w^2)^3)⁻¹
def along (d:ℝ) (x:Chart) := invCube d (x 3) (x 4)
def left (x:Chart) := near x * along (near x) x
def right (x:Chart) := far x * along (far x) x
def down (a b c:ℝ) (x:Chart) :=
  a * along (near x) x + b * along (far x) x + c/4 * along 0 x

def regular (a b c:ℝ) (x:Chart) : Chart :=
  ![2*c*(right x-left x),2*c*left x,-a*left x-b*right x,
    -down a b c x*x 3,-down a b c x*x 4]

@[simp] lemma near_rays : near rays=1 := by simp [near,rays]
@[simp] lemma far_rays : far rays=1 := by simp [far,rays,near]

lemma regular_first : regular a b c rays 0=0 := by
  simp only [regular,Matrix.cons_val_zero,right,left,far_rays,near_rays,sub_self,mul_zero]

lemma regular_last : regular a b c rays 4=0 := by simp [regular,rays]

lemma line_norm (p:0<a) (q:0<b) : ‖pairForce a b‖=a+b := by
  have z : |-b + -a|=a+b := by rw [abs_of_neg (by linarith)];ring
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity : 0≤a+b)]
    intro i
    fin_cases i <;> simp [pairForce,Real.norm_eq_abs,abs_of_pos q,z] <;>
      linarith
  · simpa [pairForce,Real.norm_eq_abs,z] using
      norm_le_pi_norm (pairForce a b) 0

lemma lead (p:0<a) (q:0<b) (r:0<K) (d:9*(a+b)=2*K^3) :
    (-2/9:ℝ) • split a b K = (K^2)⁻¹ • pairForce a b := by
  funext i
  fin_cases i <;> simp [split,pairForce]
  · field_simp
    linarith only [d]
  · have m:=add_pos p q
    field_simp
    linarith only [d]

end ParabolicEscape
