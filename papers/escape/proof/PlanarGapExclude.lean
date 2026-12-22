import PlanarGapBarrier

/-! Incompatibility of the leading equations at positive velocity degree. -/
namespace Three.PlanarGap
noncomputable section
open ZPlane ZPlane.Body Polynomial Parity ZPlane.UV
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {σ : Fin 3 → K →+* K} {g y b a u r : E} {w e : K} {i j : Fin 3}
    (h : P.PlanarChart ι.range φ q) (A : Action φ q.stream q.t (P.map (φ.comp C)).ρ)
include h A


lemma exclude {m n : ℕ} (l : 2*m≤n) (p : 2≤n) (c : w∈ι.range)
    (v : Divisor.Coefficient P ι.range e)
    (hg : g∈φ.range) (hy : y∈φ.range) (hb : b∈φ.range) (ng : g≠0)
    (eq : let W := P.map (φ.comp C)
      Oblique.Leading W q (φ (C w)) ((m:E)*(2*(q.c*W.bend q)-W.rate q))
        (φ (C e)) (n:E) g y b) : False := by
  let W := P.map (φ.comp C)
  have nt := h.tests.nt
  have lt : W.lower q q.t=(q.c*W.bend q)*q.t := by
    rw [(PlanarChart.lower_coords (q:=q) W).2.2.1];ring
  have dg : q.stream (g*g)=0 := by rw [prodD q.law,eq.fixed];ring
  have t : q.t^2*q.stream (Transfer.second g y b)=
      ((2*n:ℕ):E)*W.rate q*(g*g)-W.lower q (g*g)+
      ((2*m:ℕ):E)*(2*(q.c*W.bend q)-W.rate q)*(g*g)+
      Transfer.remainder q (φ (C w)) g y := by
    rw [Transfer.square eq,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    dsimp only [W];ring
  obtain ⟨dz,w'⟩ := correct q.law (W.lowerLaw q) nt A.dt lt dg t
  have good : average A.σ (Transfer.remainder q (φ (C w)) g y/q.t^(2*(2*m)))=0 :=
    divides (Transfer.clean h A eq c hg hy ng v)
      (fun j => by rw [map_pow,A.preserve A.dt])
  have k : Transfer.second g y b∈φ.range :=
    φ.range.sub_mem (φ.range.mul_mem (φ.range.mul_mem ⟨2,map_ofNat φ 2⟩ hg) hb)
      (φ.range.mul_mem hy hy)
  have dn : q.stream (((2*n:ℕ):E)-((2*m:ℕ):E))=0 := by
    rw [q.law.sub,nat_fixed q.law,nat_fixed q.law,sub_zero]
  have z := barrier h A dn (regular_quotient nt (φ.range.mul_mem hg hg) _) dz
    (regular_quotient nt k _) w' good
  have diff : ((2*n:ℕ):E)-((2*m:ℕ):E)≠0 :=
    sub_ne_zero.mpr (fun e => (show 2*n≠2*m by omega) (Nat.cast_injective (R:=E) e))
  exact mul_ne_zero diff (div_ne_zero (mul_ne_zero ng ng) (pow_ne_zero _ nt)) z

end
end Three.PlanarGap
