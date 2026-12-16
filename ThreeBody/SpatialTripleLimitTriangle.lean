module

public import ThreeBody.SpatialPositiveEnd
public import ThreeBody.SpatialPositiveCriterion
public import ThreeBody.Equilateral

/-! # One rational equilateral launch with a fixed energy and zero total angular momentum -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
namespace TripleLimit
variable {M : Masses} {Q V : Triple3} {D : Set ℝ} {f : ℝ → Triple3}
  {T s t u v G a b x y : ℝ} {n : ℕ}

def masses (G : ℝ) (hg : 0<G) : Masses :=
  ⟨1,1,1,G,one_pos,one_pos,one_pos,hg⟩

def here : Triple3 := (!₂[2,-1,-1],!₂[-1,2,-1],!₂[-1,-1,2])

def mirror : Triple3 := (here.1,here.2.2,here.2.1)
def speed (a b : ℝ) : Triple3 := (-a) • here+b • mirror

variable (hg : 0<G)

lemma sides :
    ‖here.2.1-here.1‖=3*√2 ∧ ‖here.2.2-here.2.1‖=3*√2 ∧ ‖here.2.2-here.1‖=3*√2 := by
  have h (x : E) (he : ⟪x,x⟫=18) : ‖x‖=3*√2 := by
    rw [real_inner_self_eq_norm_sq] at he
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [he,mul_pow,sq_sqrt (by norm_num)]
    norm_num
  refine ⟨h _ ?_,h _ ?_,h _ ?_⟩
  all_goals
    simp only [PiLp.inner_apply,Fin.sum_univ_three]
    norm_num [here,Real.inner_apply]

lemma equilateral : Uniform.equilateral here := by
  obtain ⟨a,b,c⟩ := sides
  simp [Uniform.equilateral,Uniform.d12,Uniform.d23,Uniform.d13,a,b,c]

lemma ordinary : Sundman.ordinary here := by
  obtain ⟨a,b,c⟩ := sides
  rw [←norm_sub_rev here.1] at c
  exact (ordinary_edges _).mpr ⟨norm_pos_iff.mp (by rw [a];positivity),
    norm_pos_iff.mp (by rw [b];positivity),norm_pos_iff.mp (by rw [c];positivity)⟩

lemma size : (masses G hg).spread here=18 := by
  simp only [Masses.spread,Masses.relative,PiLp.inner_apply,Fin.sum_univ_three]
  norm_num [Masses.total,masses,here,Real.inner_apply]

lemma gravity : (masses G hg).binding here=G/√2 := by
  obtain ⟨a,b,c⟩ := sides
  rw [Masses.binding,a,b,c]
  simp only [masses]
  field_simp
  ring

lemma center : (masses G hg).center here=0 := by
  simp only [Masses.center,masses,one_smul]
  have h : here.1+here.2.1+here.2.2=0 := by
    ext i
    fin_cases i <;> norm_num [here]
  rw [h,smul_zero]

end TripleLimit
end ThreeBody.Space
