import CofactorDegree

/-! Application to the energy and product equations. -/
namespace Three
noncomputable section
open MvPolynomial

namespace RegularPair
variable {E : Type} [Field E] {T S : Poly E} {c : E} (u : RegularPair T S)
include u
lemma other : ¬T∣S :=
  fun b => u.apart ((u.t_prime.associated_of_dvd u.prime b).dvd_dvd.2)

lemma first (g : E) (w : c≠0) :
    Branch (surface T S g c) (T-C g) S := by
  have k := head_sub_C (show 0<T.totalDegree by rw [hom_deg u.kinetic u.t_nz];decide) g
  refine ⟨u.prime_surface g c,k.1.trans (hom_deg u.kinetic u.t_nz),
    hom_deg u.angular u.prime.ne_zero,?_,?_,c,?_⟩
  · rw [k.2,hom_head u.kinetic u.t_nz];exact u.t_prime
  · rw [k.2,hom_head u.kinetic u.t_nz,hom_head u.angular u.prime.ne_zero];exact u.other
  · rw [surface,divisorForm,ite_eq_right w]

lemma second (g : E) (w : c≠0) :
    Branch (surface T S g c) S (T-C g) := by
  have a := u.first g w
  have k := head_sub_C (show 0<T.totalDegree by rw [hom_deg u.kinetic u.t_nz];decide) g
  refine ⟨u.prime_surface g c,a.step,a.degree,?_,?_,c,?_⟩
  · rw [hom_head u.angular u.prime.ne_zero];exact u.prime
  · rw [k.2,hom_head u.kinetic u.t_nz,hom_head u.angular u.prime.ne_zero];exact u.apart
  · rw [surface,divisorForm,ite_eq_right w,mul_comm]

lemma face (g c : E) : Face (surface T S g c) T (divisorForm S c) := by
  by_cases z : c=0
  · have l := u.dominant g c
    rw [divisorForm,ite_eq_left z,mul_one] at l
    rw [divisorForm,ite_eq_left z]
    have k := single_face (F:=surface T S g c) (lt_of_lt_of_le (by decide : 0<2) l.1) (by rw [l.2];exact u.t_prime)
    rwa [l.2] at k
  · have r := (u.first g z).face
    have k := head_sub_C (show 0<T.totalDegree by rw [hom_deg u.kinetic u.t_nz];decide) g
    rw [k.2,hom_head u.kinetic u.t_nz] at r
    rw [divisorForm,ite_eq_right z];exact r

lemma degree {g c : E} {p a : Poly E} {Y : Poly E → Poly E}
    (d : Law Y) (t : surface T S g c∣Y (surface T S g c))
    (x : Y (T-C g)=0) (y : Y S=0)
    (le : ∀ z, (Y z).totalDegree≤z.totalDegree+1)
    (k : Cofactor Y (surface T S g c) p a) (n : ¬surface T S g c∣p)
    (v : MinimalLift (surface T S g c) a) : a.totalDegree≤1 := by
  by_cases z : c=0
  · have l := u.dominant g c
    rw [divisorForm,ite_eq_left z,mul_one] at l
    exact single_degree_bound d t le k n v (by have := l.1;omega) (by rw [l.2];exact u.t_prime)
  · exact (u.first g z).degree_bound (u.second g z) d t y x le k n v
end RegularPair

lemma hc_of_dvd {E : Type} [Field E] {F q : Poly E} {n : ℕ} (d : q.totalDegree≤n)
    (t : F∣q) : headForm F∣HC n q := by
  by_cases z : q=0
  · rw [z,HC,map_zero];exact dvd_zero _
  rcases d.eq_or_lt with e|u
  · rw [←e];exact head_dvd t z
  · rw [hc_zero _ u];exact dvd_zero _

namespace System
variable {R E : Type} [Field R] [Field E] [CharZero E] (M : System R E)

lemma flow_deg (p : Poly E) : (M.flow p).totalDegree≤p.totalDegree+1 :=
  (totalDegree_add _ _).trans (max_le (free_deg M.law M.dX (free_coeff M.free M.dc) p)
    ((force_degree _ p).trans (by omega)))

lemma flow_top (p : Poly E) (n : ℕ) (h : p.totalDegree≤n) :
    HC (n+1) (M.flow p)=M.D (HC n p) := by
  have z : HC (n+1) (force M.acceleration p)=0 :=
    hc_zero _ ((force_degree _ p).trans_lt (by omega))
  rw [flow,motion,show HC (n+1) (M.D p+force M.acceleration p)=
    HC (n+1) (M.D p)+HC (n+1) (force M.acceleration p) from map_add (homogeneousComponent (n+1)) (M.D p) (force M.acceleration p),
    z,add_zero,free_hc M.law M.dX (free_coeff M.free M.dc)]

lemma flow_initial {p a F : Poly E} (t : M.kin∣headForm F)
    (h : Cofactor M.flow F p a) (w : a.totalDegree≤1) :
    M.kin∣M.D (headForm p)-HC 1 a*headForm p := by
  have r : F∣M.flow p-a*p := cut_zero.mp (by rw [map_sub,h,sub_self])
  have d := hc_of_dvd (n:=p.totalDegree+1)
    ((totalDegree_sub _ _).trans (max_le (M.flow_deg p)
      ((totalDegree_mul _ _).trans (by omega)))) r
  have u : HC (p.totalDegree+1) (a*p)=HC 1 a*headForm p :=
    by rw [Nat.add_comm];exact top_mul w le_rfl
  rw [show HC (p.totalDegree+1) (M.flow p-a*p)=HC (p.totalDegree+1) (M.flow p)-
    HC (p.totalDegree+1) (a*p) from map_sub (homogeneousComponent (p.totalDegree+1)) (M.flow p) (a*p),M.flow_top _ _ le_rfl,u] at d
  exact dvd_trans t d
end System
end
end Three
