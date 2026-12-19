import AxisPrime

/-! Top homogeneous terms and units modulo a homogeneous prime.
The latter observation avoids a degree-by-degree factorization
of the inhomogeneous product equation. -/
namespace Three
noncomputable section
open MvPolynomial

variable {E : Type} [Field E] {p q H : Poly E} {n : ℕ}

def headForm (p : Poly E) := HC p.totalDegree p

lemma deg_of_hc {n : ℕ} (d : p.totalDegree≤n) (h : HC n p≠0) : p.totalDegree=n := by
  exact le_antisymm d (le_of_not_gt (fun b => h (hc_zero _ b)))

lemma hom_deg (h : Hom n H) (z : H≠0) : H.totalDegree=n :=
  deg_of_hc h.totalDegree_le (by rwa [hc_hom h n,ite_eq_left rfl])

lemma hom_head (h : Hom n H) (z : H≠0) : headForm H=H := by
  rw [headForm,hom_deg h z,hc_hom h n,ite_eq_left rfl]

lemma head_mul (a : p≠0) (b : q≠0) : headForm (p*q)=headForm p*headForm q := by
  rw [headForm,totalDegree_mul_of_isDomain a b]
  exact top_mul le_rfl le_rfl

lemma head_sub (d : q.totalDegree<p.totalDegree) :
    (p-q).totalDegree=p.totalDegree ∧ headForm (p-q)=headForm p := by
  have e : HC p.totalDegree (p-q)=headForm p := by
    unfold HC headForm
    rw [map_sub,show homogeneousComponent p.totalDegree q=0 from hc_zero _ d,sub_zero]
  have z : p≠0 := by
    intro h
    rw [h] at d
    simp at d
  have k := deg_of_hc ((totalDegree_sub p q).trans (max_le le_rfl d.le))
    (e.trans_ne (top_nz z))
  exact ⟨k,by rw [headForm,k,e]⟩

lemma head_sub_C (d : 0<p.totalDegree) (c : E) :
    (p-C c).totalDegree=p.totalDegree ∧ headForm (p-C c)=headForm p :=
  head_sub (by rw [totalDegree_C];exact d)

lemma head_dvd (a : p∣q) (z : q≠0) : headForm p∣headForm q := by
  obtain ⟨r,rfl⟩ := a
  rw [head_mul (left_ne_zero_of_mul z) (right_ne_zero_of_mul z)]
  exact dvd_mul_right _ _

lemma cut_head (z : 0<p.totalDegree) : (p-headForm p).totalDegree<p.totalDegree := by
  by_cases e : p-headForm p=0
  · simpa only [e,totalDegree_zero] using z
  apply deg_cut _ ((totalDegree_sub _ _).trans (max_le le_rfl
    (homhc p.totalDegree p).totalDegree_le)) _ e
  unfold HC
  rw [map_sub]
  exact sub_eq_zero.mpr ((hc_hom (homhc p.totalDegree p) p.totalDegree).trans (ite_eq_left rfl)).symm

lemma poly_high (a : p≠0) (v : ¬ IsUnit p) : 0<p.totalDegree :=
  Nat.pos_of_ne_zero (fun e => v (unit_degree a e))

lemma poly_nz (a : 0<p.totalDegree) : p≠0 := by
  intro z
  simp [z] at a

lemma unit_head (h : Hom n H) (v : Prime H) (d : 0<p.totalDegree)
    {c : E} (w : c≠0) (r : H∣p*q-C c) : H∣headForm p := by
  classical
  let A (k : ℕ) := ∃ f, H∣p*f-C c ∧ f.totalDegree=k
  have b : ∃ k, A k := ⟨_,q,r,rfl⟩
  obtain ⟨y,t,e⟩ := Nat.find_spec b
  have a : y≠0 := by
    intro u
    rw [u,mul_zero,zero_sub,dvd_neg] at t
    exact v.not_isUnit (isUnit_of_dvd_unit t ((isUnit_iff_ne_zero.mpr w).map C))
  have deg : 0<(p*y).totalDegree := by
    rw [totalDegree_mul_of_isDomain (poly_nz d) a];omega
  have m := head_sub_C deg c
  have l := head_dvd t (poly_nz (m.1.symm ▸ deg))
  rw [hom_head h v.ne_zero,m.2,head_mul (poly_nz d) a] at l
  apply (v.dvd_or_dvd l).resolve_right
  intro y0
  have u : 0<y.totalDegree := by
    have wh : ¬IsUnit (headForm y) := fun j => v.not_isUnit (isUnit_of_dvd_unit y0 j)
    exact (poly_high (top_nz a) wh).trans_le (homhc _ _).totalDegree_le
  have g : H∣p*(y-headForm y)-C c := by
    rw [mul_sub,sub_right_comm]
    exact dvd_sub t (dvd_mul_of_dvd_right y0 _)
  have k := Nat.find_min' b (show A (y-headForm y).totalDegree from ⟨_,g,rfl⟩)
  exact (cut_head u).not_ge (e.symm ▸ k)
end
end Three
