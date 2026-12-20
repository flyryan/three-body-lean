import PoleTestInverse

/-! Eight polynomial measurements in the given physical coordinates. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse
variable (p : Site)


open MvPolynomial RealPhase

def colX (i : Fin 3) : CartesianRing := X (.inr (.inl i))
def colV (i : Fin 3) : CartesianRing := X (.inl (.inl i))
def colY (s : ℝ) (i : Fin 3) : CartesianRing :=
  MvPolynomial.C s * (X (.inr (.inr i)) + MvPolynomial.C p.α * colX i)

def rows (s : ℝ) : Fin 8 → CartesianRing :=
  ![colX 0,colX 1,colX 2,colV 0,colV 1,colV 2,p.colY s 0,p.colY s 1]

theorem render {p : Site} {w : Space} (a : p.Legal w) :
    Patch.observeAt (p.rows w.1) (p.hit w) = p.code w.2 := by
  let T := eval (cartVars (p.hit w))
  have v (i : Fin 3) : T (colX i) = w.2.1 i := by
    simp only [T,colX,eval_X,cartVars,hit,read]
    rfl
  have u (i : Fin 3) : T (colV i) = w.2.2.1 i := by
    simp only [T,colV,eval_X,cartVars,hit,read]
    rfl
  have b (i : Fin 3) : T (p.colY w.1 i) = p.n w.2 i := by
    rw [colY,map_mul,map_add,map_mul,v]
    simp only [T,eval_C,eval_X,cartVars,hit,read]
    change w.1 * ((p.Y w - p.α • w.2.1) i + p.α * w.2.1 i) = _
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_add_cancel,Y,Pi.smul_apply,
      smul_eq_mul,mul_inv_cancel_left₀ a.sign.ne']
  ext i
  fin_cases i
  · exact v 0
  · exact v 1
  · exact v 2
  · exact u 0
  · exact u 1
  · exact u 2
  · exact b 0
  · exact b 1

end
end Three.PoleChart.Site
