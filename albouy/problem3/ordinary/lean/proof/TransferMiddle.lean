import TransferPartial

/-! Projecting the next equation removes the term proportional to angular momentum. -/
namespace Three.Transfer
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity SquareClasses
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {σ : Fin 3 → K →+* K} {g y b a n u : E} {w e : K} {i j : Fin 3}
    (h : P.PlanarChart ι.range φ q) (A : Action φ q.stream q.t (P.map (φ.comp C)).ρ)
include h A
variable (l : Oblique.Leading (P.map (φ.comp C)) q (φ (C w)) a (φ (C e)) n g y b)
    (c : w∈ι.range)
include l c


omit [CharZero K] [CharZero E] in
lemma tilt : fixed A.σ (φ (C w)*q.t*q.pd g) := by
  have v : q.stream (q.pd g)=0 := by
    change q.stream (q.p 1 g)=0
    norm_num [q.transport l.fixed]
  intro j
  rw [map_mul,map_mul,A.preserve (q.still (h.base _ c)),A.preserve A.dt,A.preserve v]

omit [CharZero E] in
lemma project (i : Fin 3) :
    q.stream (part A.σ i y)=part A.σ i (φ (C e))*g := by
  have k := congrArg (part A.σ i) l.next
  have r : fixed A.σ (q.t^2) := fun j => by rw [map_pow,A.preserve A.dt]
  have v : fixed A.σ (q.t^2*g) := fun j => by rw [map_mul,r j,A.preserve l.fixed]
  rw [plus,Parity.vanish i (tilt h A l c),add_zero,times i _ r,
    show φ (C e)*q.t^2*g=q.t^2*g*φ (C e) by ring,times i _ v] at k
  apply mul_left_cancel₀ (pow_ne_zero 2 h.tests.nt)
  rw [diff q.law (fun j x => (A.move j x).symm),k]
  ring

variable (s : Branch.Roots h.model.cart P.ρ σ)
include s

omit [CharZero E] in
lemma integrate (hg : g∈φ.range) (hy : y∈φ.range) (ng : g≠0) (i : Fin 3) :
    Primitive.HasIntegral P ι.range (part σ i e) := by
  obtain ⟨F,f,w⟩ := h.flow
  obtain ⟨G,z⟩ := hg
  obtain ⟨H,t⟩ := Parity.kept A.keep hy i
  refine ⟨F,G,H,f,fun e => ng (by rw [←z,e,map_zero]),?_,?_⟩
  · apply h.inj;rw [w,z,l.fixed,map_zero]
  · have p := transport (agrees h A s) i e
    change φ (C (part σ i e))=part A.σ i (φ (C e)) at p
    apply h.inj
    rw [w,t,project h A l c,map_mul,z,p]

end
end Three.Transfer
