import FreedomChain

/-! At relative height at least five, every pair of distinct
velocity coordinates satisfies an algebraic equation over positions.
If the first is free the equation remains nonzero over that coordinate. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open MvPolynomial Restriction
variable {P : Ideal Cartesian} {i j : Idx}

def scalar (i : Idx) : Polynomial R →+* Cartesian := Polynomial.eval₂RingHom C (X i)
def pair (i j : Idx) : Polynomial (Polynomial R) →+* Cartesian :=
  Polynomial.eval₂RingHom (scalar i) (X j)

lemma scan_x (i j : Idx) : pair i j (Polynomial.C Polynomial.X)=X i := by
  change Polynomial.eval₂ (scalar i) (X j) (Polynomial.C Polynomial.X)=_
  rw [Polynomial.eval₂_C]
  exact Polynomial.eval₂_X _ _

lemma scan_y (i j : Idx) : pair i j Polynomial.X=X j := Polynomial.eval₂_X _ _

lemma scan_z (i j : Idx) (r : R) : pair i j (Polynomial.C (Polynomial.C r))=C r := by
  change Polynomial.eval₂ (scalar i) (X j) (Polynomial.C (Polynomial.C r))=_
  rw [Polynomial.eval₂_C]
  exact Polynomial.eval₂_C _ _

lemma two (p : P.IsPrime) (k : (base P).height+5≤P.height) (g : i≠j) :
    ∃ f, reduceBy P (pair i j f)≠0 ∧ pair i j f∈P := by
  have := base_prime p
  let ρ := (Ideal.Quotient.mk (base P)).comp (C : ℝ →+* R)
  let : CharZero (reduced P) := ⟨by
    intro a b e
    apply Nat.cast_injective (R:=ℝ)
    apply ρ.injective
    rw [map_natCast,map_natCast,e]⟩
  let ψ : Polynomial (Polynomial R) →+* Poly (reduced P) := (reduceBy P).comp (pair i j)
  let T : Subring (Poly (reduced P)) := RingHom.range (R:=Polynomial (Polynomial R)) (S:=Poly (reduced P)) ψ
  by_contra! d
  have t : Across.Chart (P.map (reduceBy P)) {i,j} T := by
    refine ⟨?_,?_,?_⟩
    · intro a
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨Polynomial.C (Polynomial.C b),by
        simp only [ψ,RingHom.comp_apply,scan_z,reduceBy,map_C]⟩
    · intro a v
      simp only [Finset.mem_insert,Finset.mem_singleton] at v
      rcases v with rfl|rfl
      · exact ⟨Polynomial.C Polynomial.X,by
          simp only [ψ,RingHom.comp_apply,scan_x,reduceBy,map_X]⟩
      exact ⟨Polynomial.X,by simp only [ψ,RingHom.comp_apply,scan_y,reduceBy,map_X]⟩
    rintro _ ⟨f,rfl⟩ y
    exact Classical.byContradiction fun u => d f u ((still P).mp y)
  have b := t.bound ρ (reduced_prime p)
  rw [quotient_height p] at k
  have y := ((ENat.add_le_add_iff_left (Ideal.height_ne_top (base_prime p).ne_top)).mp k).trans b
  norm_num [g] at y

lemma keep (u : ¬constrains P i) {f : Polynomial R} (a : scalar i f∈P) :
    reduceBy P (scalar i f)=0 := by
  have b : f.map (Ideal.Quotient.mk (base P))=0 := Classical.byContradiction fun w => u ⟨f,w,a⟩
  change reduceBy P (Polynomial.eval₂ C (X i) f)=0
  rw [Polynomial.hom_eval₂]
  have c : (reduceBy P).comp C=C.comp (Ideal.Quotient.mk (base P)) :=
    RingHom.ext fun _ => map_C _ _
  rw [c,←Polynomial.eval₂_map,b,Polynomial.eval₂_zero]

lemma survives (u : ¬constrains P i) {f} (e : reduceBy P (pair i j f)≠0) :
    ∃ d, scalar i (f.coeff d)∉P := by
  by_contra! w
  have h : f.map ((reduceBy P).comp (scalar i))=0 := by
    ext d
    rw [Polynomial.coeff_map,Polynomial.coeff_zero,RingHom.comp_apply,keep u (w d)]
  apply e
  change reduceBy P (Polynomial.eval₂ (scalar i) (X j) f)=0
  rw [Polynomial.hom_eval₂,←Polynomial.eval_map,h,Polynomial.eval_zero]

end
end Three.RealPhase.Data.Freedom
