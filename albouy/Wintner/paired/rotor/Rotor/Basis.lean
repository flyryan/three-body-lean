module

public import VelocityTriangle.Choice

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

/-- Relative position of the first single, measured from the first member
of the slow pair. The same convention is used for the velocity. -/
def edge (e : Fin 4 ≃ ι) (x : Four.Row ι ℝ) := x (e 2) - x (e 0)

/-- The ordered velocity triangle fixes both bisectors, including their signs.
The first is the axis along the slow pair, and the second points toward vertex 2. -/
structure Frame (e : Fin 4 ≃ ι) (b : Bool) (r : Four.Row ι ℝ)
    (a w : ℝ) (d f n : V ℝ) : Prop where
  axial : 0 < a
  speed : 0 < w
  basis : Ortho d f n
  same : r (e 1) = r (e 0)
  first : r (e 2)-r (e 0) = a • d + w • f
  other : r (e 3)-r (e 0) = if b then w • f - a • d else a • d - w • f

lemma frame_exists (e : Fin 4 ≃ ι) (b : Bool) (i : r (e 1) = r (e 0))
    (u : (r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0)) ≠ 0)
    (l : len (r (e 2)-r (e 0)) = len (r (e 3)-r (e 0))) :
    ∃ a w d f n, Frame e b r a w d f n := by
  obtain ⟨a,w,d,f,n,A,W,p,j,k⟩ := VelocityTriangle.frame u l
  cases b
  · exact ⟨a,w,d,f,n,A,W,p,i,j.symm,k.symm⟩
  · exact ⟨w,a,f,d,f ⨯₃ d,W,A,switch p,i,j.symm.trans (add_comm _ _),k.symm⟩

namespace Frame

variable (g : Frame e b r a w d f n)
include g

lemma reach : d ⨯₃ edge e r = w • n := by
  rw [edge,g.first,map_add,map_smul,map_smul,cross_self,smul_zero,zero_add,g.basis.top]

lemma bisectors :
    (if b then (r (e 2)-r (e 0))-(r (e 3)-r (e 0))
     else (r (e 2)-r (e 0))+(r (e 3)-r (e 0))) = (2*a) • d ∧
    (if b then (r (e 2)-r (e 0))+(r (e 3)-r (e 0))
     else (r (e 2)-r (e 0))-(r (e 3)-r (e 0))) = (2*w) • f := by
  rw [g.first,g.other]
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> module

lemma transverse : (r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0)) ≠ 0 := by
  rw [g.first,g.other]
  intro h
  have t := g.basis.triple (a • d + w • f) (if b then w • f - a • d else a • d - w • f)
  rw [h,dotProduct_zero] at t
  have hp := mul_pos g.axial g.speed
  cases b <;>
    simp only [Bool.false_eq_true,ite_false,ite_true,add_dotProduct,sub_dotProduct,
      smul_dotProduct,smul_eq_mul,g.basis.en,g.basis.fn,g.basis.ef,g.basis.fe] at t <;>
    linarith

lemma isosceles : len (r (e 2)-r (e 0)) = len (r (e 3)-r (e 0)) := by
  rw [g.first,g.other]
  cases b <;>
    simp only [len,Bool.false_eq_true,ite_false,ite_true,add_dotProduct,sub_dotProduct,
      dotProduct_add,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      g.basis.en,g.basis.fn,g.basis.ef,g.basis.fe] <;> congr 1 <;> ring

end Frame

end Rotor
