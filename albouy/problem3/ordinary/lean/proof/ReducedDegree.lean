import SurfaceFlow

/-! Minimal total degree on a polynomial hypersurface. The top part of a
minimal lift cannot be divisible by the top part of the equation. -/
namespace Three
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {F p q : Poly E}

lemma head_degree (u : p≠0) : (headForm p).totalDegree=p.totalDegree :=
  hom_deg (homhc _ _) (top_nz u)

lemma head_pow (u : p≠0) (k : ℕ) : headForm (p^k)=(headForm p)^k := by
  induction k with
  | zero =>
    rw [pow_zero,pow_zero]
    exact hom_head (show Hom 0 (1:Poly E) by
      rw [←map_one (C : E →+* Poly E)]
      exact isHomogeneous_C ..) one_ne_zero
  | succ k ih => rw [pow_succ,pow_succ,head_mul (pow_ne_zero _ u) u,ih]

lemma exact_pow (u : p≠0) (k : ℕ) : (p^k).totalDegree=p.totalDegree*k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ u) u,ih,Nat.mul_succ]

lemma head_difference (h : p.totalDegree=q.totalDegree) (k : headForm p=headForm q)
    (d : 0<p.totalDegree) : (p-q).totalDegree<p.totalDegree := by
  by_cases z : p-q=0
  · simpa only [z,totalDegree_zero] using d
  apply deg_cut _ ((totalDegree_sub _ _).trans (max_le le_rfl h.ge)) _ z
  unfold headForm at k
  rw [←h] at k
  exact (map_sub (homogeneousComponent p.totalDegree) p q).trans (sub_eq_zero.mpr k)

lemma head_remove (a : 0<F.totalDegree) (z : p≠0) (b : headForm F∣headForm p) :
    ∃ y : Poly E, y.totalDegree+F.totalDegree=p.totalDegree ∧
      (p-F*y).totalDegree<p.totalDegree := by
  obtain ⟨y,h⟩ := b
  have n := poly_nz a
  have t := top_nz z
  change headForm p≠0 at t
  have u := right_ne_zero_of_mul (h.symm.trans_ne t)
  have e := congrArg totalDegree h
  rw [totalDegree_mul_of_isDomain (show headForm F≠0 from top_nz n) u,
    head_degree z,head_degree n] at e
  have g := congrArg (HC p.totalDegree) h
  have hc (q : Poly E) : HC q.totalDegree (headForm q)=headForm q :=
    (hc_hom (homhc ..) _).trans (ite_eq_left rfl)
  rw [hc p,show HC p.totalDegree (headForm F*y)=HC F.totalDegree (headForm F)*headForm y by
    rw [e];exact top_mul (homhc ..).totalDegree_le le_rfl,hc F] at g
  exact ⟨y,by omega,head_difference
    (by rw [totalDegree_mul_of_isDomain n u];exact e)
    (by rw [head_mul n u];exact g) (by omega)⟩

def MinimalLift (F p : Poly E) := ∀ q, cut F q=cut F p → p.totalDegree≤q.totalDegree

lemma least_lift (F p : Poly E) : ∃ q, cut F q=cut F p ∧ MinimalLift F q := by
  classical
  let A (n) := ∃ q, cut F q=cut F p ∧ q.totalDegree=n
  have b : ∃ n, A n := ⟨_,p,rfl,rfl⟩
  obtain ⟨q,e,r⟩ := Nat.find_spec b
  exact ⟨q,e,fun y k => r.symm ▸ Nat.find_min' b (show A y.totalDegree from ⟨y,k.trans e,rfl⟩)⟩

lemma MinimalLift.top (r : MinimalLift F p) (a : 0<F.totalDegree) (z : p≠0) :
    ¬headForm F∣headForm p := by
  intro k
  obtain ⟨y,_,t⟩ := head_remove a z k
  exact t.not_ge (r _ (by rw [map_sub,map_mul,cut_self,zero_mul,sub_zero]))

lemma minimal_of_top (k : ¬headForm F∣headForm p) :
    MinimalLift F p := by
  intro q e
  by_contra! d
  have t : F∣p-q := cut_zero.mp (by rw [map_sub,e,sub_self])
  have z : p-q≠0 := sub_ne_zero.mpr (fun u => d.ne (congrArg totalDegree u.symm))
  exact k (by rw [←(head_sub d).2];exact head_dvd t z)

lemma product_leading {H : Poly E} (v : Prime H) (r : H∣headForm F)
    (a : ¬H∣headForm p) (b : ¬H∣headForm q)
    (n : p≠0) (m : q≠0) : MinimalLift F (p*q) := by
  apply minimal_of_top
  rw [head_mul n m]
  exact fun u => (v.dvd_or_dvd (dvd_trans r u)).elim a b
end
end Three
