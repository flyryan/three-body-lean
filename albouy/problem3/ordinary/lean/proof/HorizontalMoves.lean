import TiltBarrier

/-! Three symmetric changes of the two columns. They act on
actual Cartesian position polynomials over the real constants. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial
abbrev R := Poly ℝ
abbrev Xd := left ℝ
abbrev Yd := right ℝ
def embedQ : R →+* Phase := C.comp pos
def projection (P : Ideal Phase) := P.comap embedQ
def Holds (I : Ideal R) (a b c d : ℝ) : Prop :=
  ∃ D : R → R, Law D ∧ (∀ t, D (C t)=0) ∧ Maintains D I ∧
    (∀ i, D (Xd i)=C a*Xd i+C b*Yd i) ∧ (∀ i, D (Yd i)=C c*Xd i+C d*Yd i)

variable {P : Ideal Phase} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
variable {x y : V Phase} {a b c d : ℝ}

lemma embed_x (i) : embedQ (Xd i)=Xcol i := rfl
lemma embed_y (i) : embedQ (Yd i)=Ycol i := rfl
lemma embed_c (r) : embedQ (C r)=sc r := rfl

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 900000 in
lemma tangent (k : Low m h ℓ P) (p : P∈(equationsOf S).minimalPrimes)
    (ok : ∀ r∈S, m.Valid r) (s : m.Invariant P)
    (fx : fixed m x) (fy : fixed m y) (l : ∀ i, m.impulse x y (m.errL ℓ i)∈P)
    (u : ∀ i, (m.c11 • x-m.c12 • y) i=sc a*Xcol i+sc b*Ycol i)
    (v : ∀ i, (m.c22 • y-m.c12 • x) i=sc c*Xcol i+sc d*Ycol i) :
    Holds (projection P) a b c d := by
  let U : V R := (C a : R) • Xd+(C b : R) • Yd
  let V : Three.V R := (C c : R) • Xd+(C d : R) • Yd
  let A := derivVec (pack U V)
  have da : Law A := deriv_law _
  let B := bracket (m.impulse x y) m.derivative
  have db : Law B := law_bracket (m.impulse_law _ _) m.law
  have ix (q) : B (embedQ q)=m.impulse x y (m.derivative (embedQ q)) := by
    have w : m.impulse x y (embedQ q)=0 := derivVec_C _ _
    unfold B
    rw [bracket,w,m.law.zero,sub_zero]
  have ux (i) : A (Xd i)=C a*Xd i+C b*Yd i := derivVec_X _ _
  have vy (i) : A (Yd i)=C c*Xd i+C d*Yd i := derivVec_X _ _
  have eq (q) : B (embedQ q)=embedQ (A q) := by
    induction q using MvPolynomial.induction_on with
    | C t =>
      rw [ix,embed_c,m.dsc,(m.impulse_law _ _).zero,
        show A (C t)=0 from derivVec_C _ _,map_zero]
    | add f g r z => rw [map_add,db.add,da.add,map_add,r,z]
    | mul_X f i r =>
      have a0 : B (embedQ (X i))=embedQ (A (X i)) := by
        rw [ix,show m.derivative (embedQ (X i))=velocity i from m.Dq i]
        cases i with
        | inl i =>
          change (m.impulse x y ∘ edgeV .x) i=embedQ (A (Xd i))
          rw [m.impulse_ve1,u,ux,map_add,map_mul,map_mul,embed_x,embed_y,embed_c,embed_c]
        | inr i =>
          change (m.impulse x y ∘ edgeV .y) i=embedQ (A (Yd i))
          rw [m.impulse_ve2,v,vy,map_add,map_mul,map_mul,embed_x,embed_y,embed_c,embed_c]
      rw [map_mul,prodD db,prodD da,map_add,map_mul,map_mul,r,a0]
  refine ⟨A,da,derivVec_C _,?_,ux,vy⟩
  intro q t
  change embedQ (A q)∈P
  rw [←eq,ix]
  exact allowed k p ok (q:=q) (s _ t) fx fy l

def α (m : Data) := m.m₁⁻¹+m.m₂⁻¹
def β (m : Data) := m.m₂⁻¹
def γ (m : Data) := m.m₂⁻¹+m.m₃⁻¹

lemma motions (k : Low m h ℓ P) (p : P∈(equationsOf S).minimalPrimes)
    (ok : ∀ r∈S, m.Valid r) (s : m.Invariant P) :
    Holds (projection P) (α m) 0 (-(β m)) 0 ∧
    Holds (projection P) 0 (-(β m)) 0 (γ m) ∧
    Holds (projection P) (-(β m)) (α m) (γ m) (-(β m)) := by
  refine ⟨tangent k p ok s fixed_x fixed_zero (fun i => ?_) ?_ ?_,
    tangent k p ok s fixed_zero fixed_y (fun i => ?_) ?_ ?_,
    tangent k p ok s fixed_y fixed_x (fun i => ?_) ?_ ?_⟩
  · change first m _∈P
    rw [first_L];exact P.zero_mem
  · intro i;simp [c11,α]
  · intro i;simp [c12,β]
  · change last m _∈P
    rw [last_L];exact P.zero_mem
  · intro i;simp [c12,β]
  · intro i;simp [c22,γ]
  · have e := m.jShift Ycol Xcol ℓ
    rw [cross_flip Ycol Xcol,add_neg_cancel] at e
    exact (show m.impulse Ycol Xcol (m.errL ℓ i)=0 from congrFun e i).symm ▸ P.zero_mem
  · intro i;simp [c11,c12,α,β];ring
  · intro i;simp [c22,c12,γ,β];ring

end
end Three.RealPhase.Data.Restriction
