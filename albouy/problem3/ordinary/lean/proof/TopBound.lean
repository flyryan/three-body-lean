import TopReduction

/-! The degree bound is imposed on the ring of conserved elements.
A witness q for the derivative may require simultaneous multiplication
of both entries by a power of B. All graphs below use ordinary
polynomials after this multiplication, with no formal negative powers. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type} [Field K] {F T B : Poly K}
  {D Z : hypersurface F → hypersurface F} {s : ℕ}

structure Compatible (B : Poly K) (D Z : hypersurface F → hypersurface F) : Prop where
  law : Law D
  zlaw : Law Z
  base : D (cut F B)=0
  fixed : Z (cut F B)=0

def Raised (B : Poly K) (D Z : hypersurface F → hypersurface F) (s : ℕ) :=
  ∀ (p : Poly K), D (cut F p)=0 → ∃ (i : ℕ) (q : Poly K),
    cut F q=cut F (B^i)*Z (cut F p) ∧ q.totalDegree≤B.totalDegree*i+p.totalDegree+s

def Attained (D Z : hypersurface F → hypersurface F) (s n : ℕ) (p q : Poly K) :=
  D (cut F p)=0 ∧ cut F q=Z (cut F p) ∧ p.totalDegree≤n ∧ q.totalDegree≤n+s

lemma apply_power {A : Type} [CommRing A] {Y : A → A} (d : Law Y) {x : A}
    (z : Y x=0) (n : ℕ) (p) : Y (x^n*p)=x^n*Y p := by
  have a : Y (x^n)=0 := by
    cases n with
    | zero => rw [pow_zero,d.one]
    | succ k => rw [powerD d,z,mul_zero]
  rw [prodD d,a,zero_mul,zero_add]

namespace Compatible
variable (f : Compatible B D Z)
include f

lemma shift (n : ℕ) (p : Poly K) : D (cut F (B^n*p))=cut F (B^n)*D (cut F p) := by
  rw [map_mul,map_pow,apply_power f.law f.base]

lemma zshift (n : ℕ) (p : Poly K) : Z (cut F (B^n*p))=cut F (B^n)*Z (cut F p) := by
  rw [map_mul,map_pow,apply_power f.zlaw f.fixed]

lemma consistency (a : LeadingBranch F T B) (u : Raised B D Z s)
    {p q : Poly K} {n : ℕ} (w : Attained D Z s n p q)
    (h : T∣HC n p) : T∣HC (n+s) q := by
  obtain ⟨d,g,l,t⟩ := w
  by_cases e : cut F p=0
  · rw [e,f.zlaw.zero] at g
    exact dvd_trans a.face.divides (hc_of_dvd t (cut_zero.mp g))
  obtain ⟨v,y,b⟩ := a.scale_low e l h
  have k : D (cut F v)=0 := by rw [y,map_mul,prodD f.law,f.base,d];ring
  obtain ⟨i,r,j,z⟩ := u v k
  refine a.scale_unique (k:=i+1) (q:=r) ?_ t ?_
  · rw [j,y,map_mul _ B,prodD f.zlaw,f.fixed,zero_mul,zero_add,←g,pow_succ,
      mul_assoc,map_mul _ (B^i),map_mul _ B]
  · rw [Nat.mul_succ];omega

lemma drop (a : LeadingBranch F T B) (v : 0<s) (u : Raised B D Z s)
    (silent : ∀ n p q, Attained D Z s n p q → T∣HC (n+s) q) : Raised B D Z (s-1) := by
  intro p hp
  obtain ⟨k,q,h,t⟩ := u p hp
  by_cases bad : cut F q=0
  · exact ⟨k,0,by rw [map_zero,←h,bad],by simp⟩
  have l : Attained D Z s (B.totalDegree*k+p.totalDegree) (B^k*p) q :=
    ⟨by rw [f.shift,hp,mul_zero],by rw [f.zshift,h],
     (totalDegree_mul _ _).trans (by rw [exact_pow a.nz]),t⟩
  obtain ⟨r,e,d⟩ := a.scale_low bad t (silent _ _ _ l)
  refine ⟨k+1,r,?_,?_⟩
  · rw [e,map_mul,h,pow_succ',map_mul _ B,mul_assoc]
  · rw [Nat.mul_succ];omega

theorem top_witness (a : LeadingBranch F T B) (u : ∃ s, Raised B D Z s)
    {p q : Poly K} (g : D (cut F p)=0) (z : cut F q=Z (cut F p))
    (v : ¬T∣headForm q) (h : p.totalDegree<q.totalDegree) :
    ∃ s, Raised B D Z s ∧ ∃ n p q, Attained D Z s n p q ∧ ¬T∣HC (n+s) q := by
  classical
  let s := Nat.find u
  have m : Raised B D Z s := Nat.find_spec u
  have n : 0<s := by
    by_contra! e
    obtain ⟨i,r,k,d⟩ := m p g
    rw [←z,←map_mul] at k
    have l := a.power_minimal v i r k
    rw [totalDegree_mul_of_isDomain (pow_ne_zero _ a.nz) (nz_of_head v),exact_pow a.nz] at l
    omega
  refine ⟨s,m,?_⟩
  by_contra! j
  exact Nat.find_min u (show s-1<s by omega) (f.drop a n m j)

#print axioms top_witness
end Compatible
end
end Three
