import ConeDifferential

/-! How to lower a degree on a product level. B is a homogeneous
multiplier (1 on the energy level). Passing from p to B p before
subtracting a multiple of F is what permits reduction by T alone. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type} [Field K] {T F B : Poly K}

structure LeadingBranch (F T B : Poly K) : Prop where
  face : Face F T B
  pos : 0<F.totalDegree
  top : headForm F=T*B
  other : ¬T∣B
  homogeneous : Hom B.totalDegree B

namespace LeadingBranch
variable (a : LeadingBranch F T B)
include a

lemma nz : B≠0 := fun k => a.other (by rw [k];exact dvd_zero _)
lemma high : headForm B=B := hom_head a.homogeneous a.nz
lemma power_high (k : ℕ) : headForm (B^k)=B^k := by rw [head_pow a.nz,a.high]
lemma power_out (k : ℕ) : ¬T∣B^k := fun l => a.other (a.face.prime.dvd_of_dvd_pow l)

lemma scale_low {p : Poly K} {n : ℕ}
    (n0 : cut F p≠0) (le : p.totalDegree≤n) (z : T∣HC n p) :
    ∃ q : Poly K, cut F q=cut F (B*p) ∧ q.totalDegree<B.totalDegree+n := by
  have u : p≠0 := fun l => n0 (by rw [l,map_zero])
  rcases le.eq_or_lt with e|v
  · subst n
    have k : headForm F∣headForm (B*p) := by
      rw [a.top,head_mul a.nz u,a.high,mul_comm B]
      exact mul_dvd_mul z (dvd_refl B)
    obtain ⟨y,_,w⟩ := head_remove a.pos (mul_ne_zero a.nz u) k
    refine ⟨B*p-F*y,by rw [map_sub,map_mul _ F,cut_self,zero_mul,sub_zero],?_⟩
    rwa [totalDegree_mul_of_isDomain a.nz u] at w
  exact ⟨B*p,rfl,(totalDegree_mul _ _).trans_lt (Nat.add_lt_add_left v _)⟩

lemma power_minimal {p : Poly K} (v : ¬T∣headForm p) (k : ℕ) :
    MinimalLift F (B^k*p) := by
  have u := nz_of_head v
  apply minimal_of_top
  rw [head_mul (pow_ne_zero _ a.nz) u,a.power_high]
  exact fun h => (a.face.prime.dvd_or_dvd (dvd_trans a.face.divides h)).elim (a.power_out _) v

lemma scale_unique {p q : Poly K} {k n : ℕ}
    (h : cut F q=cut F (B^k*p)) (w : p.totalDegree≤n)
    (l : q.totalDegree<B.totalDegree*k+n) : T∣HC n p := by
  rcases w.eq_or_lt with e|v
  · subst n
    by_contra bad
    have r := a.power_minimal (p:=p) bad k q h
    rw [totalDegree_mul_of_isDomain (pow_ne_zero _ a.nz) (nz_of_head (P:=T) (q:=p) bad),
      exact_pow a.nz] at r
    exact l.not_ge r
  rw [hc_zero _ v]
  exact dvd_zero _

end LeadingBranch
end
end Three
