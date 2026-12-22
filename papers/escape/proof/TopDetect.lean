import CutDer

/-! Detection on the leading branch. The derivative is multiplied
by a single common scalar first. This puts the image of a chosen
integral strictly above its original degree with a visible top. -/
namespace Three
noncomputable section
open MvPolynomial
variable {K : Type} [Field K] {F T B : Poly K} {D Z : hypersurface F → hypersurface F}

def CutBound {A : Type} [CommRing A] (π : Poly K →+* A) (Z : A → A) :=
  ∃ n : ℕ, ∀ p, ∃ q, π q=Z (π p) ∧ q.totalDegree ≤ p.totalDegree+n

lemma CutBound.scale {A : Type} [CommRing A] {π : Poly K →+* A} {Z : A → A}
    (h : CutBound π Z) (a : Poly K) : CutBound π (fun x => π a*Z x) := by
  obtain ⟨n,d⟩ := h
  refine ⟨n+a.totalDegree,?_⟩
  intro p
  obtain ⟨q,e,k⟩ := d p
  exact ⟨a*q,by rw [map_mul,e],(totalDegree_mul _ _).trans (by omega)⟩

lemma CutBound.raises (u : CutBound (cut F) Z) (B) (D : hypersurface F → hypersurface F) :
    ∃ s, Raised B D Z s := by
  obtain ⟨n,l⟩ := u
  refine ⟨n,?_⟩
  intro p _
  obtain ⟨q,e,k⟩ := l p
  exact ⟨0,q,by rw [pow_zero,map_one,one_mul,e],by simpa using k⟩

theorem LeadingBranch.amplify (l : LeadingBranch F T B) (h : Hom 2 T) {p}
    (v : Z (cut F p)≠0) :
    ∃ a q : Poly K, cut F q=cut F a*Z (cut F p) ∧
      ¬T∣headForm q ∧ p.totalDegree<q.totalDegree := by
  obtain ⟨w,e⟩ := cut_onto F (Z (cut F p))
  obtain ⟨k,b,y,u⟩ := l.face.expose w (fun g => v (e.symm.trans (cut_zero.mpr g)))
  let i : Idx := Sum.inl 0
  let t := (X i : Poly K)^(p.totalDegree+1)
  have j : (X i : Poly K)≠0 := X_ne_zero _
  have nz : t≠0 := pow_ne_zero _ j
  have out : ¬T∣(X i : Poly K) := by
    intro d
    have b := totalDegree_le_of_dvd_of_isDomain d j
    rw [hom_deg h l.face.prime.ne_zero,totalDegree_X] at b
    omega
  have x : ¬T∣headForm t := by
    unfold t
    rw [head_pow j,hom_head (show Hom 1 (X i : Poly K) from isHomogeneous_X _ _) j]
    exact fun g => out (l.face.prime.dvd_of_dvd_pow g)
  refine ⟨t*B^k,t*b,?_,?_,?_⟩
  · rw [map_mul,y,map_mul _ t,map_mul _ (B^k),e,mul_assoc]
  · rw [head_mul nz (nz_of_head u)]
    exact fun g => (l.face.prime.dvd_or_dvd g).elim x u
  rw [totalDegree_mul_of_isDomain nz (nz_of_head u),show t.totalDegree=p.totalDegree+1
      from totalDegree_X_pow _ _]
  omega

theorem Compatible.visible (f : Compatible B D Z) (l : LeadingBranch F T B)
    (h : Hom 2 T) (b : CutBound (cut F) Z) {p}
    (u : D (cut F p)=0) (z : Z (cut F p)≠0) :
    ∃ W s, Compatible B D W ∧ (∀ x, Z x=0 → W x=0) ∧ Raised B D W s ∧
      ∃ n p q, Attained D W s n p q ∧ ¬T∣HC (n+s) q := by
  obtain ⟨a,q,e,g,k⟩ := l.amplify h z
  let W := fun x => cut F a*Z x
  have w (x) (v : Z x=0) : W x=0 := by rw [show W x=cut F a*Z x from rfl,v,mul_zero]
  have c : Compatible B D W := ⟨f.law,f.zlaw.scale _,f.base,w _ f.fixed⟩
  obtain ⟨s,v,j⟩ := c.top_witness l ((b.scale a).raises B D) u (q:=q) e g k
  exact ⟨W,s,c,w,v,j⟩

#print axioms Compatible.visible
end
end Three
