module

public import Tilt.Frame

/-! Orthogonal projection of the equations and of angular momentum. -/
@[expose] public section
noncomputable section
namespace Tilt
open scoped Matrix
variable {F : Type} [Field F]

theorem comp_scale (q : Q F) (e : V F) (a : F) :
    comp q (a • e) = a • comp q e :=
  funext fun _ => dotProduct_smul a _ _
theorem comp_add (q : Q F) (e f : V F) : comp q (e+f) = comp q e + comp q f :=
  funext fun _ => dotProduct_add _ _ _
theorem comp_zero (q : Q F) : comp q 0 = 0 := funext fun _ => dotProduct_zero _

theorem comp_diff {D : Derivation ℤ F F} {q v : Q F}
    (h : ∀ i, diffV D (q i) = v i) (e : V F) :
    diffV D (comp q e) = comp v e + comp q (diffV D e) := by
  ext i
  rw [diffV_apply,comp,diffDot,h]
  rfl

theorem Ortho.recover {e f n : V F} (a : Ortho e f n) {q : Q F} (h : comp q n = 0) (i) :
    q i = (comp q e i) • e + (comp q f i) • f := by
  have m := a.resolve (q i)
  rw [show q i ⬝ᵥ n = 0 from congrFun h i,zero_smul,add_zero] at m
  exact m

theorem Ortho.rigid {e f n : V F} (a : Ortho e f n) {q : Q F} (h : comp q n = 0)
    (nq : plane q ≠ 0) : comp q e ≠ 0 ∧ comp q f ≠ 0 := by
  have c (i j) : q i - q j = (comp q e i-comp q e j) • e + (comp q f i-comp q f j) • f := by
    rw [a.recover h i,a.recover h j,sub_smul,sub_smul]
    abel
  constructor <;> intro z <;> apply nq <;> rw [plane,c,c] <;>
    simp only [z,Pi.zero_apply,sub_self,zero_smul,zero_add,add_zero,map_smul,
      LinearMap.smul_apply,cross_self,smul_zero]

variable [Algebra ℝ F] {M : System}
theorem System.spin_component (M : System) (q v : Q F) {e f n : V F} (a : Ortho e f n) :
    M.spin q v ⬝ᵥ n = M.ip (comp q e) (comp v f) - M.ip (comp q f) (comp v e) := by
  rw [System.spin,M.projection,System.axial_eq,System.ip_eq,System.ip_eq]
  unfold comp
  simp only [dotProduct_comm _ n,a.triple]
  ring

variable [LinearOrder F] [IsStrictOrderedRing F] [Roots F] {D : Derivation ℤ F F}
  {q v : Q F} {e f n : V F} {m l o k : F}

theorem Track.planar (s : Track D M q v) : comp q (plane q) = 0 := by
  have p (i : Idx) (h : (q i-q 2) ⬝ᵥ plane q = 0) :
      q i ⬝ᵥ plane q = q 2 ⬝ᵥ plane q := sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans h)
  have a := p 0 (dot_self_cross _ _)
  have b := p 1 (dot_cross_self _ _)
  have g := M.projection q (plane q)
  rw [s.centered,zero_dotProduct,System.axial_eq] at g
  simp only [comp,a,b] at g
  have z : q 2 ⬝ᵥ plane q = 0 := by
    apply (mul_eq_zero.mp (show (M.total:F)*(q 2 ⬝ᵥ plane q)=0 from ?_)).resolve_left M.total_pos.ne'
    rw [System.total,add_mul,add_mul]; exact g.symm
  ext i
  fin_cases i
  · exact a.trans z
  · exact b.trans z
  · exact z

omit [IsStrictOrderedRing F] in
theorem System.normal {n : V F} (M : System) (h : comp q n = 0) :
    comp (M.accel q) n = 0 := by
  have hn (i) : q i ⬝ᵥ n = 0 := congrFun h i
  ext i
  simp only [comp,System.accel,Fin.sum_univ_three,add_dotProduct,smul_dotProduct,
    sub_dotProduct,hn,sub_zero,smul_zero,add_zero,Pi.zero_apply]

structure Projected (D : Derivation ℤ F F) (M : System) (q v : Q F)
    (e f n : V F) (m l o k : F) : Prop where
  path : Track D M q v
  frame : Frame D (M.spin q v) n e f m l o k
  inside : comp q n = 0
  tri : plane q ≠ 0

namespace Projected
variable (p : Projected D M q v e f n m l o k)
include p

section
omit [IsStrictOrderedRing F]

theorem xv : comp v e = diffV D (comp q e) - o • comp q f := by
  rw [comp_diff p.path.first,p.frame.de,comp_scale,add_sub_cancel_right]

theorem yv : comp v f = diffV D (comp q f) + o • comp q e := by
  rw [comp_diff p.path.first,p.frame.df,comp_add,comp_scale,comp_scale,p.inside,smul_zero,
    add_zero,neg_smul,add_assoc,neg_add_cancel,add_zero]

theorem zv : comp v n = k • comp q f := by
  have g := comp_diff p.path.first n
  rw [p.inside,p.frame.dn,comp_scale,neg_smul,← sub_eq_add_neg] at g
  exact sub_eq_zero.mp (g.symm.trans (funext fun _ => map_zero D))

theorem lock : l = k * M.ip (comp q f) (comp q f) := by
  have a := p.frame.basis
  have g := M.spin_component q v a.cycle
  rw [p.inside,M.ip_swap 0,M.ip_zero,sub_zero,p.zv,M.ip_scale,p.frame.split,
    add_dotProduct,smul_dotProduct,smul_dotProduct,a.en,a.ne,smul_zero,add_zero,smul_eq_mul,
    mul_one] at g
  exact g

end

theorem kp : 0 < k := by
  have hp := M.ip_pos (p.frame.basis.rigid p.inside p.tri).2
  exact pos_of_mul_pos_left (p.lock ▸ p.frame.lp) hp.le

theorem perpendicular : M.ip (comp q e) (comp q f) = 0 := by
  have a := p.frame.basis
  have g := M.spin_component q v a.cycle.cycle
  rw [p.inside,M.ip_swap 0,M.ip_zero,p.zv,M.ip_scale,p.frame.split,add_dotProduct,
    smul_dotProduct,smul_dotProduct,a.ef,a.nf,smul_zero,smul_zero,add_zero] at g
  exact (mul_eq_zero.mp (sub_eq_zero.mp (g.symm.trans rfl)).symm).resolve_left p.kp.ne'

end Projected
end Tilt
