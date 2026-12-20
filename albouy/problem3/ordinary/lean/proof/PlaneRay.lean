import PlaneAvoid
import JetTotal

/-! Straight-line drift in the projective parameter, including
specialization to an invariant irreducible factor. -/
namespace Three.ZPlane.Body
noncomputable section
open Polynomial
variable {K E : Type*} [Field K] [Field E] {P : Body K} {S : Subring K}

structure Ray (P : Body E) (z : E) (D : E → E) : Prop extends
    P.Step D (P.t z) (z*P.t z) (-z*P.s z) (P.s z) where
  dz : D z=0

namespace Ray
variable {Q : Body E} {z : E} {D : E → E} (r : Q.Ray z D)
include r
lemma dt : D (Q.t z)=0 := by
  simp only [t,r.law.sub,r.dr,prodD r.law,r.dx,r.dz]
  ring
lemma ds : D (Q.s z)=0 := by
  simp only [s,r.law.add,r.dy,prodD r.law,r.dd,r.dz]
  ring
lemma cuts (g : Q.Good) (h : Q.Clear z) : Cuts r.law Q.q := by
  apply affine_cuts (x:=Q.ξ) (y:=Q.η) (u:=Q.u z) (v:=Q.v z) r.law
  · intro i; rw [r.plus,u,l];ring
  · intro i; rw [r.minus,v,m];ring
  · intro i
    rw [u,prodD r.law,r.dt,l,r.law.add,prodD r.law,r.da,r.db,r.dz]
    ring
  · intro i
    rw [v,prodD r.law,r.ds,m,r.law.sub,prodD r.law,r.da,r.db,r.dz]
    ring
  · exact fun i => mul_ne_zero (h.nl i) h.nt
  · intro i j e
    convert mul_ne_zero (g.det i j e) (pow_ne_zero 2 h.nt) using 1
    unfold u l ξ t det
    ring
  · exact h.gap
  · exact g.sq

lemma positions :
    Q.x∈(track r.law).ratios ∧ Q.r∈(track r.law).ratios ∧ Q.y∈(track r.law).ratios ∧
    Q.d∈(track r.law).ratios := by
  have l : D (z*Q.t z)=0 := by rw [prodD r.law,r.dz,r.dt];ring
  have m : D (-z*Q.s z)=0 := by rw [prodD r.law,r.law.neg,r.dz,r.ds];ring
  let J := track r.law
  exact ⟨J.shift_ratio r.dx r.dt,J.shift_ratio r.dr l,
    J.shift_ratio r.dy m,J.shift_ratio r.dd r.ds⟩
end Ray

structure Flow (P : Body K) (S : Subring K) (D : K[X] → K[X]) : Prop where
  law : Law D
  param : D X=0
  base : ∀ a∈S, D (C a)=0
  dx : D (C P.x)=C P.r-X*C P.x
  dr : D (C P.r)=X*(C P.r-X*C P.x)
  dy : D (C P.y)= -X*(C P.y+X*C P.d)
  dd : D (C P.d)=C P.y+X*C P.d

variable {D : K[X] → K[X]} {φ : K[X] →+* E} {F : E → E}

lemma Flow.ray (d : P.Flow S D) (M : P.Model S) (e : Law F)
    (l : ∀ x, F (φ x)=φ (D x)) :
    (P.map (φ.comp C)).Ray (φ X) F := by
  refine ⟨⟨e,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
    simp only [map,t,s,Function.comp_apply,RingHom.comp_apply,l,d.param,d.dx,d.dr,d.dy,d.dd,
      map_sub,map_zero,map_mul,map_add,map_neg]
  · intro i;rw [d.base _ (M.a i),map_zero]
  · intro i;rw [d.base _ (M.b i),map_zero]

lemma Flow.extend [CharZero E] (d : P.Flow S D) {p : K[X]}
    (ker : ∀ r, φ r=0 ↔ p∣r) (e : p∣D p) :
    ∃ F : E → E, Law F ∧ ∀ x, F (φ x)=φ (D x) := by
  have b : Rule φ (φ ∘ D) := d.law.post φ
  let J := descend b (kill ker b ((ker _).mpr e))
  obtain ⟨F,f,w⟩ := J.total
  exact ⟨F,f,fun x => w _ _ ⟨x,rfl,rfl⟩⟩

end
end Three.ZPlane.Body
