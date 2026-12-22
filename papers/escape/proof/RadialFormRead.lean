import FlightCasesFinal

/-! Polynomial expressions regular away from the two denominators. -/
namespace Three.RadialForm
noncomputable section
open MvPolynomial LineValue
variable {K E F : Type} [Field K] [Field E] [Field F] {k : ℝ →+* K} {i : ℝ →+* E}
  {P : LineValue.Point K E} {T r : E} {a b : K}

abbrev Expr := MvPolynomial (Fin 4) ℝ

def data (T r : E) : Fin 4 → E := ![T,r,r⁻¹,(r+T)⁻¹]

def read (i : ℝ →+* E) (T r : E) : Expr →+* E := eval₂Hom i (data T r)

lemma read_X (i : ℝ →+* E) (T r : E) (j : Fin 4) :
    read i T r (X j)=data T r j := eval₂Hom_X' _ _ _

lemma read_C (i : ℝ →+* E) (T r : E) (c : ℝ) :
    read i T r (C c)=i c := eval₂Hom_C _ _ _

lemma read_map (u : E →+* F) (i : ℝ →+* E) (T r : E) (p : Expr) :
    u (read i T r p)=read (u.comp i) (u T) (u r) p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [read_C,read_C,RingHom.comp_apply]
  | add p q v w => rw [map_add,map_add,map_add,v,w]
  | mul_X p j v =>
      rw [map_mul,map_mul,map_mul,v,read_X,read_X]
      fin_cases j <;> simp [data,map_inv₀]

lemma regular (A : Value P T a) (B : Value P r b) (h : b≠0) (g : b+a≠0)
    (k : ℝ →+* K) (p : Expr) : read (P.i.comp k) T r p ∈ P.S := by
  have q (j : Fin 4) : data T r j ∈ P.S := by
    fin_cases j
    · exact A.reg
    · exact B.reg
    · exact B.unit h
    exact (B.add A).unit g
  induction p using MvPolynomial.induction_on with
  | C c => rw [read_C,RingHom.comp_apply];exact P.constant _
  | add p q v w => rw [map_add];exact P.S.add_mem v w
  | mul_X p j v => rw [map_mul,read_X];exact P.S.mul_mem v (q j)
end
end Three.RadialForm
