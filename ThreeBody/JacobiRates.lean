module

public import ThreeBody.DropOrder
public import ThreeBody.OrderingIff

/-! # Relative velocity coefficients of a triangle released from rest

Take the base vector x and the scaled Jacobi vector y of the apex.
These three real coefficients give x' = A x + B y, y' = k B x + C y.
They are defined by projections, independently of any choice of axes.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release
open Axis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M : Masses} {Q V : Bodies E} {T t : ℝ} {q v : ℝ → Bodies E}

def coeff (a b u : E) := (‖b‖^2*⟪u,a⟫-⟪a,b⟫*⟪u,b⟫)/area2 a b

lemma swap_area (a b : E) : area2 b a = area2 a b := by
  rw [area2,area2,real_inner_comm b a,mul_comm]

lemma recover {a b : E} (h : 0 < area2 a b) (A B : ℝ) :
    coeff a b (A • a+B • b) = A := by
  rw [coeff,div_eq_iff h.ne']
  simp only [area2,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_comm b a]
  ring

lemma recover_other {a b : E} (h : 0 < area2 a b) (A B : ℝ) :
    coeff b a (A • a+B • b) = B := by
  rw [add_comm]
  exact recover (by rwa [swap_area]) _ _

def A (M : Masses) (Q V : Bodies E) := coeff (x Q) (y M Q) (x V)
def B (M : Masses) (Q V : Bodies E) := coeff (y M Q) (x Q) (x V)
def C (M : Masses) (Q V : Bodies E) := coeff (y M Q) (x Q) (y M V)

lemma components_eq (hq : triangle Q) (hs : ∀ u w, M.angular Q V u w = 0) :
    x V = A M Q V • x Q + B M Q V • y M Q ∧
    y M V = (mass M * B M Q V) • x Q + C M Q V • y M Q := by
  obtain ⟨a,b,c,hx,hy⟩ := resolved hq hs
  have h := positive M hq
  rw [A,B,C,hx,hy,recover h,recover_other h,recover_other h]
  exact ⟨rfl,rfl⟩

lemma Drop.resolve (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    x (v t) = A M (q t) (v t) • x (q t) + B M (q t) (v t) • y M (q t) ∧
    y M (v t) = (mass M * B M (q t) (v t)) • x (q t) + C M (q t) (v t) • y M (q t) :=
  components_eq (H.rank t ht) (H.no_spin ht)

lemma resolves (H : Segment M T q v) (ht : t ∈ Ioo 0 T) :
    x (v t) = A M (q t) (v t) • x (q t) + B M (q t) (v t) • y M (q t) ∧
    y M (v t) = (mass M * B M (q t) (v t)) • x (q t) + C M (q t) (v t) • y M (q t) :=
  components_eq (H.rank t (Ioo_subset_Ico_self ht)) (H.spin t ht)

lemma impulse_eq (M : Masses) (hq : triangle Q) (V : Bodies E) :
    impulse M Q V = B M Q V * Real.sqrt (area2 (x Q) (y M Q)) := by
  have ha := positive M hq
  have hh := Real.sqrt_pos.mpr ha
  rw [impulse,momentum,B,coeff,turn,swap_area (x Q) (y M Q),real_inner_comm (y M Q) (x Q)]
  field_simp
  rw [Real.sq_sqrt ha.le]

lemma coeff_diff {f g h : ℝ → E} (df : DifferentiableAt ℝ f t)
    (dg : DifferentiableAt ℝ g t) (dh : DifferentiableAt ℝ h t)
    (hp : 0 < area2 (f t) (g t)) :
    DifferentiableAt ℝ (fun s => coeff (f s) (g s) (h s)) t := by
  exact (((dg.norm_sq ℝ).mul (dh.inner ℝ df)).sub
    ((df.inner ℝ dg).mul (dh.inner ℝ dg))).div
    (((df.norm_sq ℝ).mul (dg.norm_sq ℝ)).sub ((df.inner ℝ dg).pow 2)) hp.ne'

lemma rates_at (hq : triangle (q t)) (hs : HasDerivAt q (v t) t)
    (ha : HasDerivAt v (M.accel (q t)) t) :
    DifferentiableAt ℝ (fun s => A M (q s) (v s)) t ∧
    DifferentiableAt ℝ (fun s => B M (q s) (v s)) t ∧
    DifferentiableAt ℝ (fun s => C M (q s) (v s)) t := by
  obtain ⟨a,b⟩ := axes_deriv M hs
  obtain ⟨u,w⟩ := axes_deriv M ha
  have hp := positive M hq
  exact ⟨coeff_diff a.differentiableAt b.differentiableAt u.differentiableAt hp,
    coeff_diff b.differentiableAt a.differentiableAt u.differentiableAt (by rwa [swap_area]),
    coeff_diff b.differentiableAt a.differentiableAt w.differentiableAt (by rwa [swap_area])⟩

lemma Drop.coefficients (H : Drop M T q v) (ht : t ∈ Icc 0 T) :
    DifferentiableAt ℝ (fun s => A M (q s) (v s)) t ∧
    DifferentiableAt ℝ (fun s => B M (q s) (v s)) t ∧
    DifferentiableAt ℝ (fun s => C M (q s) (v s)) t :=
  rates_at (H.rank t ht) (H.speed t ht) (H.newton t ht)

end ThreeBody.Release
