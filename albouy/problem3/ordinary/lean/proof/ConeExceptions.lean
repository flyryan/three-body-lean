import ConeEdges

/-! A sign-moved divisor on the kinetic cone avoids double roots
and loss of degree for all three squared distances along a free line. -/
namespace Three.System
noncomputable section
open MvPolynomial RealPhase
variable {R K E : Type} [Field R] [Field K] [Field E] (M : System R K)

lemma kinetic_rigid : Rigid M.P M.kin := by
  intro σ s
  have v (e) := (M.velocity e).fixed σ
  rw [kin,map_mul,map_add,map_dot,map_dot,first,second]
  simp only [smap,map_addv,map_C,map_inv₀,map_ofNat,v,s.base _ M.det_const,map_add,
    s.base _ M.ic,s.base _ M.jc,s.base _ M.kc]

lemma edge_rigid (e : Edge) : Rigid M.P (M.vel e ⋆₃ M.vel e) := by
  intro σ _
  rw [map_dot,(M.velocity e).fixed]

lemma disc_rigid (e : Edge) : Rigid M.P (discPoly (M.edge e) (M.vel e)) := by
  intro σ s
  have f : σ ∘ M.edge e=M.edge e := by
    cases e
    · exact s.pos
    · exact s.other
    · exact s.both
  have t : MvPolynomial.map σ ∘ coeffs (M.edge e)=coeffs (M.edge e) := by
    funext i
    change MvPolynomial.map σ (C (M.edge e i))=C (M.edge e i)
    rw [map_C,show σ (M.edge e i)=M.edge e i from congrFun f i]
  rw [discPoly,map_sub,map_mul,M.edge_rigid e σ s,map_C,map_dot σ,f,map_pow,
      map_dot (MvPolynomial.map σ) (coeffs _) _,t,(M.velocity e).fixed]

variable {M} [CharZero K]

theorem cone_good (t : Prime M.kin) {p : Poly K} {ψ : Poly K →+* E} (k : PairKernel ψ M.kin p)
    {σ : K →+* K} (s : Fixes M.P σ) (z : ψ (MvPolynomial.map σ p)≠0) (e : Edge) :
    Good ((ψ.comp C) ∘ M.edge e) (ψ ∘ M.vel e) := by
  obtain ⟨a,b⟩ := M.edge_pencils e
  have u := M.kinetic_rigid σ s
  have v := M.velocity e
  have nz := a.avoid M.P.real M.weight_kin t (deg_dot v.degree v.degree)
    k u (M.edge_rigid e σ s) z
  have nd := b.avoid M.P.real M.weight_kin t (disc_deg v _) k u (M.disc_rigid e σ s) z
  rw [map_dot] at nz
  refine ⟨?_,nz,?_⟩
  · rw [←map_dot]
    exact (map_ne_zero_iff (ψ.comp C) (ψ.comp C).injective).mpr (M.edge_nz e)
  · rw [discPoly,map_sub,map_mul,map_pow,map_dot ψ (M.vel e) (M.vel e),
      map_dot ψ (coeffs _) (M.vel e),map_coeffs] at nd
    intro bad
    apply nd
    rw [←map_dot (ψ.comp C) (M.edge e) (M.edge e),mul_comm ((ψ ∘ M.vel e) ⋆₃ (ψ ∘ M.vel e))] at bad
    exact sub_eq_zero.mpr (sub_eq_zero.mp bad).symm

#print axioms cone_good
end
end Three.System
