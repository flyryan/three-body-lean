import TriangleFormBend

/-! A pointwise determinant now replaces generic real-branch positivity. -/
namespace Three.TriangleForm
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Symmetry
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {P : Ideal Phase} {r : Snapshot} {q : Poly ℝ}


variable {a b x y : V Phase} {c d : ℝ}
theorem allows (k : Low m h ℓ P) (p : HasPoint m P) (g : m.derivative (C (pos q))∈P)
    (fa : fixed m a) (fb : fixed m b) (l : ∀ i, m.impulse a b (m.errL ℓ i)∈P) :
    m.impulse a b (m.derivative (C (pos q)))∈P := by
  by_contra n
  have t := curvature k fa fb fixed_x fixed_zero g n l
    (fun i => by change first m (m.errL ℓ i)∈P;rw [first_L];exact P.zero_mem)
  let f := m.derivative (C (pos q))
  let D := m.impulse a b
  let E := first m
  let H := m.H-sc h
  have w : E f∈P := first_mem k p (q:=q) g
  change (D f)^2*E (E H) - D f*E f*(E (D H)+D (E H)) + (E f)^2*D (D H)∈P at t
  have u : (D f)^2*E (E H)∈P := by
    have a := P.sub_mem t (P.mul_mem_right (D (D H)) (P.pow_mem_of_mem w 2 (by decide)))
    have b := P.add_mem a (P.mul_mem_right (E (D H)+D (E H)) (P.mul_mem_left (D f) w))
    simpa only [add_sub_cancel_right,sub_add_cancel] using b
  exact k.prime.mul_notMem (fun z => n (k.prime.mem_of_pow_mem 2 z)) (x_out k.prime) u

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 900000 in
lemma moves {a b : ℝ} (k : Low m h ℓ P) (p : HasPoint m P) (s : m.Invariant P)
    (fx : fixed m x) (fy : fixed m y) (l : ∀ i, m.impulse x y (m.errL ℓ i)∈P)
    (u : ∀ i, (m.c11 • x-m.c12 • y) i=sc a*Xcol i+sc b*Ycol i)
    (v : ∀ i, (m.c22 • y-m.c12 • x) i=sc c*Xcol i+sc d*Ycol i) :
    Restriction.Holds (projection P) a b c d := by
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
      rw [ix,Restriction.embed_c,m.dsc,(m.impulse_law _ _).zero,
        show A (C t)=0 from derivVec_C _ _,map_zero]
    | add f g r z => rw [map_add,db.add,da.add,map_add,r,z]
    | mul_X f i r =>
      have a0 : B (embedQ (X i))=embedQ (A (X i)) := by
        rw [ix,show m.derivative (embedQ (X i))=velocity i from m.Dq i]
        cases i with
        | inl i =>
          change (m.impulse x y ∘ edgeV .x) i=embedQ (A (Xd i))
          rw [m.impulse_ve1,u,ux,map_add,map_mul,map_mul,embed_x,embed_y,Restriction.embed_c,Restriction.embed_c]
        | inr i =>
          change (m.impulse x y ∘ edgeV .y) i=embedQ (A (Yd i))
          rw [m.impulse_ve2,v,vy,map_add,map_mul,map_mul,embed_x,embed_y,Restriction.embed_c,Restriction.embed_c]
      rw [map_mul,prodD db,prodD da,map_add,map_mul,map_mul,r,a0]
  refine ⟨A,da,derivVec_C _,?_,ux,vy⟩
  intro q t
  change embedQ (A q)∈P
  rw [←eq,ix]
  exact allows k p (q:=q) (s _ t) fx fy l


end
end Three.TriangleForm
