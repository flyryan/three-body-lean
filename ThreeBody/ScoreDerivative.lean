module

public import ThreeBody.ShapeGain

/-! # A shape measurement from the side lengths and their rates of change -/
@[expose] public section
noncomputable section
open Set
open scoped RealInnerProductSpace
namespace ThreeBody.Round
open ThreeBody.Uniform

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {Q V : Bodies E} {q : ℝ → Bodies E} {t : ℝ} {S : Set ℝ}

/-- Half of the derivative of the squared length of each side. -/
def r12 (Q V : Bodies E) := ⟪leftGap Q,leftGap V⟫
def r23 (Q V : Bodies E) := ⟪rightGap Q,rightGap V⟫
def r13 (Q V : Bodies E) := ⟪Q.2.2-Q.1,V.2.2-V.1⟫

theorem gain_distances (Q V : Bodies E) :
    gain Q V =
      (d12 Q^2+d23 Q^2+d13 Q^2)*(r12 Q V+r23 Q V+r13 Q V) -
        sumSq Q * (d12 Q*r12 Q V+d23 Q*r23 Q V+d13 Q*r13 Q V) := by
  change gain Q V =
    ((‖leftGap Q‖^2)^2+(‖rightGap Q‖^2)^2+(‖Q.2.2-Q.1‖^2)^2)*
      (r12 Q V+r23 Q V+r13 Q V) - sumSq Q *
        (d12 Q*r12 Q V+d23 Q*r23 Q V+d13 Q*r13 Q V)
  unfold gain numerator sides gram jet variation mix model Form.det
  unfold r12 r23 r13 sumSq d12 d23 d13
  rw [← gap_sum Q,← gap_sum V,norm_add_sq_real]
  simp only [inner_add_left,inner_add_right,real_inner_comm (leftGap V) (rightGap Q)]
  unfold leftGap rightGap
  ring

theorem gain_radial {c : ℝ} (hr : Sundman.Radial Q V c) : gain Q V = 0 := by
  simp only [gain,numerator,sides,gram,jet,variation,mix,model,Form.det,hr.1,hr.2,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
  ring

lemma det_half (hd : HasDerivWithinAt q V S t) :
    HasDerivWithinAt (fun u => (sides (q u)).det) (mix (sides (q t)) (jet (q t) V)) S t ∧
    HasDerivWithinAt (fun u => half (q u)) (mix (jet (q t) V) model) S t := by
  have ha : HasDerivWithinAt (fun u => (q u).1) V.1 S t :=
    by simpa using hd.hasFDerivWithinAt.fst.hasDerivWithinAt
  have hb : HasDerivWithinAt (fun u => (q u).2.1) V.2.1 S t :=
    by simpa using hd.hasFDerivWithinAt.snd.fst.hasDerivWithinAt
  have hc : HasDerivWithinAt (fun u => (q u).2.2) V.2.2 S t :=
    by simpa using hd.hasFDerivWithinAt.snd.snd.hasDerivWithinAt
  have hx : HasDerivWithinAt (fun u => leftGap (q u)) (leftGap V) S t := hb.sub ha
  have hy : HasDerivWithinAt (fun u => rightGap (q u)) (rightGap V) S t := hc.sub hb
  constructor
  · convert! (hx.norm_sq.mul hy.norm_sq).sub ((hx.inner ℝ hy).pow 2) using 1
    simp only [mix,gram,sides,jet,variation]
    ring
  convert! ((hx.norm_sq.mul_const model.c).add (hy.norm_sq.mul_const model.a)).sub
    (((hx.inner ℝ hy).const_mul 2).mul_const model.b) using 1
  simp only [mix,jet,variation]
  ring

theorem score_deriv (hd : HasDerivWithinAt q V S t) (hq : triangle (q t)) :
    HasDerivWithinAt (fun u => score (q u)) (rate (q t) V) S t := by
  obtain ⟨ha,hb⟩ := det_half hd
  have hh := (half_pos hq).ne'
  convert! (ha.const_mul 3).div (hb.pow 2) (pow_ne_zero 2 hh) using 1
  simp only [Pi.pow_apply,rate,gain,numerator]
  rw [← show half (q t) = mix (sides (q t)) model from rfl]
  field_simp
  ring

end ThreeBody.Round
