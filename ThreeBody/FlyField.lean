module

public import ThreeBody.EscapeSeven
public import ThreeBody.NewtonDrop
public import ThreeBody.CompactEnd

/-! # Complex square-root coordinates for a close pair and one escaping body -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

/-- Square root of the base, its derivative, the outer Jacobi vector,
its physical velocity, and the instantaneous inner energy. -/
abbrev Phase := ℂ × ℂ × ℂ × ℂ × ℝ
def root (z : Phase) : ℂ := z.1
def rate (z : Phase) : ℂ := z.2.1
def outer (z : Phase) : ℂ := z.2.2.1
def speed (z : Phase) : ℂ := z.2.2.2.1
def innerEnergy (z : Phase) : ℝ := z.2.2.2.2
def base (z : Phase) := root z ^ 2
def length (z : Phase) := ‖root z‖^2
def flowBase (z : Phase) := root z * rate z
def minus (z : Phase) := outer z - (1/2:ℝ) • base z
def plus (z : Phase) := outer z + (1/2:ℝ) • base z
def domain : Set Phase := {z | 0 < ‖minus z‖ ∧ 0 < ‖plus z‖}

def tide (z : Phase) := (1/2:ℝ) • (pull (minus z) - pull (plus z))
def gravity (z : Phase) := (-3/2:ℝ) • (pull (minus z) + pull (plus z))
def bend (z : Phase) :=
  innerEnergy z • root z + length z • (conj (root z) * tide z)
def change (z : Phase) := 2 * ⟪flowBase z,tide z⟫

def field (z : Phase) : Phase :=
  (rate z,bend z,length z • speed z,length z • gravity z,change z)

lemma base_norm (z : Phase) : ‖base z‖ = length z := norm_pow _ _
lemma length_nn (z : Phase) : 0 ≤ length z := sq_nonneg _
lemma domain_open : IsOpen domain := by
  have hm : Continuous minus := by unfold minus outer base root; fun_prop
  have hp : Continuous plus := by unfold plus outer base root; fun_prop
  exact (isOpen_lt continuous_const hm.norm).inter (isOpen_lt continuous_const hp.norm)

lemma pull_regular {f : Phase → ℂ} {z : Phase}
    (hf : ContDiffAt ℝ 1 f z) (hp : 0 < ‖f z‖) :
    ContDiffAt ℝ 1 (fun p => pull (f p)) z := by
  have h := ((hf.norm ℝ (norm_pos_iff.mp hp)).pow 3).inv (pow_ne_zero 3 hp.ne')
  exact h.smul hf

lemma field_regular (z : Phase) (hz : z ∈ domain) : ContDiffAt ℝ 1 field z := by
  have hm := pull_regular (f := minus) (by unfold minus outer base root; fun_prop) hz.1
  have hp := pull_regular (f := plus) (by unfold plus outer base root; fun_prop) hz.2
  have ht : ContDiffAt ℝ 1 tide z := (hm.sub hp).const_smul _
  have hg : ContDiffAt ℝ 1 gravity z := (hm.add hp).const_smul _
  have hl : ContDiffAt ℝ 1 length z := contDiffAt_fst.norm_sq ℝ
  have hc : ContDiffAt ℝ 1 (fun p => conj (root p)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z contDiffAt_fst
  have hch : ContDiffAt ℝ 1 change z := by
    have ha : ContDiffAt ℝ 1 flowBase z := by unfold flowBase root rate; fun_prop
    exact contDiffAt_const.mul (ha.inner ℝ ht)
  unfold field bend
  unfold root at hc ⊢
  unfold rate innerEnergy speed
  fun_prop

end ThreeBody.Release.Escape.Lift
