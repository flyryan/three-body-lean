import ShiftIndependent

/-! Reaching a leading term on either branch of the product equation.
Two successive homogeneous cancellations are needed to bound the degree
of a shifted representative, since both parities may occur. -/
namespace Three
noncomputable section
open MvPolynomial

variable {E : Type} [Field E] {F H B p : Poly E}

structure Branch (F H B : Poly E) : Prop where
  prime : Prime F
  degree : H.totalDegree=2
  step : B.totalDegree=2
  reduced : Prime (headForm H)
  distinct : ¬headForm H∣headForm B
  split : ∃ c : E, F=H*B-C c

namespace Branch
variable (d : Branch F H B)
include d

lemma hn : H≠0 := poly_nz (by rw [d.degree];decide)
lemma bn : B≠0 := poly_nz (by rw [d.step];decide)

lemma dominant :
    F.totalDegree=4 ∧ headForm F=headForm H*headForm B := by
  obtain ⟨c,rfl⟩ := d.split
  have k : (H*B).totalDegree=4 := by rw [totalDegree_mul_of_isDomain d.hn d.bn,d.degree,d.step]
  have t := head_sub_C (show 0<(H*B).totalDegree by rw [k];decide) c
  exact ⟨t.1.trans k,t.2.trans (head_mul d.hn d.bn)⟩

lemma top : headForm H∣headForm F := by rw [d.dominant.2];exact dvd_mul_right _ _

lemma zero_unit : ¬F∣B := by
  rintro ⟨q,t⟩
  have qn := right_ne_zero_of_mul (t.symm.trans_ne d.bn)
  have h := d.step
  rw [t,totalDegree_mul_of_isDomain d.prime.ne_zero qn,d.dominant.1] at h
  omega

lemma shift_nonzero (u : ¬F∣p) (i : ℕ) : ¬F∣B^i*p :=
  fun k => (d.prime.dvd_or_dvd k).elim (fun v => d.zero_unit (d.prime.dvd_of_dvd_pow v)) u

omit d in
lemma replace_one {c : E} (e : F=H*B-C c) (p y : Poly E) :
    cut F (B*(p-H*y)+C c*y)=cut F (B*p) := by
  have t : B*(p-H*y)+C c*y=B*p-F*y := by rw [e];ring
  rw [t,map_sub,map_mul (cut F) F,cut_self,zero_mul,sub_zero]

lemma lower_both (n : p≠0) (u : headForm H∣headForm p)
    (v : ∀ q, cut F q=cut F (B*p) → headForm H∣headForm q) :
    ∃ y, y.totalDegree≤p.totalDegree ∧ (p-H*y).totalDegree+2≤p.totalDegree := by
  obtain ⟨y,b,k⟩ := head_remove (show 0<H.totalDegree by rw [d.degree];decide) n u
  rw [d.degree] at b
  by_cases t : (p-H*y).totalDegree+2≤p.totalDegree
  · exact ⟨y,by omega,t⟩
  have w : p-H*y≠0 := poly_nz (by omega)
  obtain ⟨c,e⟩ := d.split
  have l := v _ (replace_one e p y)
  have s : (C c*y).totalDegree<(B*(p-H*y)).totalDegree := by
    rw [totalDegree_mul_of_isDomain d.bn w,d.step]
    apply lt_of_le_of_lt (totalDegree_mul _ _)
    rw [totalDegree_C]
    omega
  rw [(head_add s).2,head_mul d.bn w] at l
  have g := (d.reduced.dvd_or_dvd l).resolve_left d.distinct
  obtain ⟨r,o,j⟩ := head_remove (show 0<H.totalDegree by rw [d.degree];decide) w g
  rw [d.degree] at o
  refine ⟨y+r,(totalDegree_add _ _).trans (by omega),?_⟩
  rw [mul_add,←sub_sub]
  omega

lemma advance (n : p≠0) (u : headForm H∣headForm p)
    (v : ∀ q, cut F q=cut F (B*p) → headForm H∣headForm q) :
    ∃ q, cut F q=cut F (B*p) ∧ q.totalDegree≤p.totalDegree := by
  obtain ⟨y,b,k⟩ := d.lower_both n u v
  obtain ⟨c,e⟩ := d.split
  refine ⟨_,replace_one e p y,(totalDegree_add _ _).trans (max_le ?_ ?_)⟩
  · exact (totalDegree_mul _ _).trans (by rw [d.step];omega)
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add];exact b)

theorem expose (u : ¬F∣p) :
    ∃ i : ℕ, ∃ q, cut F q=cut F (B^i*p) ∧ ¬headForm H∣headForm q := by
  by_contra! bad
  apply unbounded_shifts d.prime d.reduced d.top d.distinct (by rw [d.step];decide)
    u p.totalDegree
  intro i
  induction i with
  | zero => exact ⟨p,by rw [pow_zero,one_mul],le_rfl⟩
  | succ i ih =>
    obtain ⟨q,e,b⟩ := ih
    have n : q≠0 := by
      intro z
      apply d.shift_nonzero u i
      rw [←cut_zero,←e,z,map_zero]
    have t : cut F (B*q)=cut F (B^(i+1)*p) := by rw [map_mul,e,←map_mul,pow_succ',mul_assoc]
    obtain ⟨r,h,k⟩ := d.advance n (bad i _ e)
      (fun y g => bad (i+1) y (g.trans t))
    exact ⟨r,h.trans t,k.trans b⟩
#print axioms expose
end Branch
end
end Three
