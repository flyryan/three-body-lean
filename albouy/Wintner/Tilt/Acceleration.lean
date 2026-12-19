module

public import Tilt.Shape

/-! Projection onto the two orthonormal label coordinates. -/
@[expose] public section
noncomputable section
namespace Tilt
variable {F : Type} [Field F] [Algebra ℝ F] [LinearOrder F] [IsStrictOrderedRing F] [Roots F]
  {D : Derivation ℤ F F} {M : System} {q v : Q F} {e f n A B : V F}
  {m l o k X Y z : F}

namespace Shape
variable (s : Shape D M q v e f n A B m l o k X Y z)
include s

theorem dynamics : Dynamics D m l o k X Y z
    (loop (fun i j => (M.bond A B (lengths q Y) i j).a))
    (loop (fun i j => (M.bond A B (lengths q Y) i j).b))
    (loop (fun i j => (M.bond A B (lengths q Y) i j).c)) := by
  refine ⟨s.rates,?_,?_,?_⟩
  · rw [← pull_aa M s.xx B s.rates.yp, s.site.ax,s.xx]
    simp only [diffV_mul,diffV_add,s.dA,s.dB,M.ip_add,M.ip_scale,s.basis.aa,s.basis.ab]
    ring
  · rw [← pull_bb M s.yy A s.rates.yp,s.site.ay,s.xx,s.yy]
    simp only [diffV_mul,diffV_add,s.dA,s.dB,map_neg,M.ip_add,M.ip_sub,M.ip_scale,
      s.basis.bb,s.basis.ba]
    ring
  · rw [← pull_ab M s.yy A s.rates.yp,s.site.ay,s.xx,s.yy]
    simp only [diffV_mul,diffV_add,s.dA,s.dB,map_neg,M.ip_add,M.ip_sub,M.ip_scale,
      s.basis.aa,s.basis.ab]
    ring

end Shape
end Tilt
