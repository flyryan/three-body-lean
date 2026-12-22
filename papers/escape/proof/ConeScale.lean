import ConeNormal

/-! A divisor fixed by signs on the cone has an ordinary polynomial
representative over the Cartesian positions after rescaling. -/
namespace Three
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] {T p : Poly K} {σ : K →+* K}

lemma cut_scale (a : Hom 2 T) (t : Prime T) (s : MvPolynomial.map σ T=T)
    (n : cut T p≠0) (h : cut T p∣cut T (MvPolynomial.map σ p)) :
    ∃ c, cut T (MvPolynomial.map σ p)=cut T (C c*p) := by
  obtain ⟨b,e⟩ := h
  obtain ⟨q,rfl⟩ := cut_onto T b
  obtain ⟨r,u,m⟩ := least_lift T q
  obtain ⟨v,g,j⟩ := least_lift T p
  by_cases y : r=0
  · exact ⟨0,by simp only [e,←u,y,map_zero,mul_zero,zero_mul]⟩
  have l : v≠0 := by
    intro k;rw [k,map_zero] at g;exact n g.symm
  have z : 0<T.totalDegree := by rw [hom_deg a t.ne_zero];decide
  have b := product_leading (H:=headForm T) (by rw [hom_head a t.ne_zero];exact t)
    (dvd_refl _) (j.top z l) (m.top z y) l y
  have eq : cut T (MvPolynomial.map σ v)=cut T (v*r) := by
    rw [←cutEndo_at s,g,cutEndo_at,e,map_mul,g,u]
  have d := (b _ eq).trans (totalDegree_le_of_support_subset (support_map_subset σ v))
  rw [totalDegree_mul_of_isDomain l y] at d
  obtain k := totalDegree_eq_zero_iff_eq_C.mp (show r.totalDegree=0 by omega)
  exact ⟨r.coeff 0,by rw [e,←u,mul_comm,←map_mul,←k]⟩

lemma Solvable.fix_mod (w : Solvable T) (a : Hom 2 T) (t : Prime T)
    (s : MvPolynomial.map σ T=T) (n : cut T p≠0)
    (h : cut T p∣cut T (MvPolynomial.map σ p))
    {q} (b : Short q) (e : cut T p=cut T q) : q∣MvPolynomial.map σ q := by
  obtain ⟨c,g⟩ := cut_scale a t s n h
  have y := congrArg (cutEndo s) e
  rw [cutEndo_at,cutEndo_at,g,map_mul,e,←map_mul] at y
  have r := ((b.map σ).sub (b.scale c)).zero w (cut_zero.mp (by rw [map_sub,←y,sub_self]))
  rw [sub_eq_zero.mp r];exact dvd_mul_left _ _

lemma Solvable.fixed (w : Solvable T) (s : MvPolynomial.map σ T=T)
    (e : cut T (MvPolynomial.map σ p)=cut T p) {q} (b : Short q) (f : cut T p=cut T q) :
    MvPolynomial.map σ q=q := by
  have y := congrArg (cutEndo s) f
  rw [cutEndo_at,cutEndo_at,e,f] at y
  exact sub_eq_zero.mp (((b.map σ).sub b).zero w (cut_zero.mp (by rw [map_sub,←y,sub_self])))

namespace System
variable [CharZero K] {M : System R K}

lemma cone_rational (w : Solvable M.kin)
    (g : ∀ σ : K →+* K, Fixes M.P σ → cut M.kin (MvPolynomial.map σ p)=cut M.kin p) :
    ∃ a : K, a≠0 ∧ C a∈M.H.L ∧ ∃ q∈M.H.L, cut M.kin (C a*p)=cut M.kin q := by
  obtain ⟨q,b,u⟩ := w.reduce p
  have e := sub_eq_zero.mp ((map_sub (cut M.kin) p q).symm.trans (cut_zero.mpr u))
  have f : Rigid M.P q := fun σ s => w.fixed (M.kinetic_rigid σ s) (g σ s) b e
  obtain ⟨a,na,ha,h⟩ := M.H.of_rigid (M.H.independent M.free M.dc) f
  exact ⟨_,na,ha,_,h,by rw [map_mul,map_mul,e]⟩

theorem cone_clearing (t : Prime M.kin) (u : UniqueFactorizationMonoid (hypersurface M.kin))
    (w : Solvable M.kin) (n : cut M.kin p≠0) (st : cut M.kin p∣cut M.kin (M.D p)) :
    ∃ a : K, a≠0 ∧ ∃ q∈M.H.L, cut M.kin (C a*p)=cut M.kin q := by
  obtain ⟨q,b,y⟩ := w.reduce p
  have e := sub_eq_zero.mp ((map_sub (cut M.kin) p q).symm.trans (cut_zero.mpr y))
  have m : q≠0 := by intro z;rw [z,map_zero] at e;exact n e
  obtain ⟨j,hj⟩ := exists_coeff_ne_zero m
  have f : Rigid M.P (C (q.coeff j)⁻¹*q) := fun σ s =>
    normal_fixed m (w.fix_mod M.weight_kin t (M.kinetic_rigid σ s) n (cone_stable t u st s) b e) hj
  obtain ⟨a,na,_,h⟩ := M.H.of_rigid (M.H.independent M.free M.dc) f
  exact ⟨_,mul_ne_zero na (inv_ne_zero hj),_,h,by
    rw [map_mul C,mul_assoc];simp only [map_mul (cut M.kin),e]⟩

#print axioms cone_clearing
end System
end
end Three
