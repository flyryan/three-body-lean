import PoleFlatRead

/-! Reading six coordinates by Cartesian polynomials at fixed inverse scale. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase.Data
variable {p : Site} {z : State} {w : Space} {l x : V ℝ}
namespace Pair
variable (a : Pair l) (p : Site)


open RealPhase MvPolynomial Site

def project (r : V ℝ) (v : V CartesianRing) : CartesianRing :=
  (MvPolynomial.C ∘ r) ⋆₃ v

lemma value (r : V ℝ) (v : V CartesianRing) (t : Snapshot) {q : V ℝ}
    (h : ∀ i, eval (cartVars t) (v i) = q i) :
    eval (cartVars t) (project r v) = r ⋆₃ q := by
  simp only [project,dot3,map_add,map_mul,Function.comp_apply,eval_C,h]

def rows (s : ℝ) : Fin 6 → CartesianRing :=
  ![project a.i colX,project a.j colX,project a.i colV,project a.j colV,
    project a.i (p.colY s),project a.j (p.colY s)]

variable {p}

theorem render (k : p.Legal w) :
    Patch.observeAt (a.rows p w.1) (p.hit w) = a.code p w.2 := by
  have x (i) : eval (cartVars (p.hit w)) (colX i) = w.2.1 i := by
    simp only [colX,eval_X,cartVars,hit,Site.read]
    rfl
  have y (i) : eval (cartVars (p.hit w)) (colV i) = w.2.2.1 i := by
    simp only [colV,eval_X,cartVars,hit,Site.read]
    rfl
  have n (i) : eval (cartVars (p.hit w)) (p.colY w.1 i) = p.n w.2 i := by
    rw [colY,map_mul,map_add,map_mul,x]
    simp only [eval_C,eval_X,cartVars,hit,Site.read]
    change w.1 * ((p.Y w - p.α • w.2.1) i + p.α * w.2.1 i) = _
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_add_cancel,Y,Pi.smul_apply,
      smul_eq_mul,mul_inv_cancel_left₀ k.sign.ne']
  ext i
  fin_cases i
  · exact value _ _ _ x
  · exact value _ _ _ x
  · exact value _ _ _ y
  · exact value _ _ _ y
  · exact value _ _ _ n
  · exact value _ _ _ n

end Pair

end
end Three.PoleFlat
