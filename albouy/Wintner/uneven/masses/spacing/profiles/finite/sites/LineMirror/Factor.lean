module

public import LineMirror.Turning

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open MvPolynomial

def gap : Eqn := X 1-X 0-2
def along : Eqn →ₐ[ℤ] Polynomial ℤ := aeval ![Polynomial.X,Polynomial.X+2]
def liftX : Polynomial ℤ →ₐ[ℤ] Eqn := Polynomial.aeval (X 0)

lemma read_gap (u v : ℝ) : aeval ![u,v] gap=v-u-2 := by
  simp [gap]

lemma not_unit : ¬IsUnit gap := by
  intro b
  have h:=b.map (aeval ![(0:ℝ),2])
  rw [read_gap,sub_zero,sub_self] at h
  exact h.ne_zero rfl

lemma read_along (p : Eqn) (u : ℝ) :
    Polynomial.aeval u (along p)=aeval ![u,u+2] p := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [along,aeval_C,aeval_C]
    simp only [AlgHom.commutes]
  | add _ _ hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,aeval_X]
    fin_cases i <;> simp [along,map_ofNat]

lemma remainder (p : Eqn) : gap ∣ p-liftX (along p) := by
  have pair (i : Fin 2) : gap ∣ X i-liftX (along (X i)) := by
    fin_cases i
    · simp [along,liftX]
    · have e : X 1-liftX (along (X 1))=gap := by
        simp [along,liftX,gap,map_ofNat]
        ring
      exact e.symm ▸ dvd_refl _
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [along,aeval_C,AlgHom.commutes,algebraMap_eq]
    simp
  | add _ _ hp hq =>
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul,map_mul]
    have h:=dvd_add (dvd_mul_of_dvd_left hp (X i))
      (dvd_mul_of_dvd_right (pair i) (liftX (along p)))
    convert h using 1
    ring

lemma split {p : Eqn} (h : p≠0) :
    ∃ (n : ℕ) (q : Eqn),p=gap^n*q ∧ along q≠0 := by
  obtain ⟨n,q,k,r⟩:=WfDvdMonoid.max_power_factor' h not_unit
  refine ⟨n,q,r,fun e=>k ?_⟩
  simpa only [e,map_zero,sub_zero] using remainder q

end

end LineMirror
