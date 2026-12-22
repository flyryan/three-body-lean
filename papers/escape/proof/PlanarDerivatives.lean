import PlaneBase

namespace Three.ZPlane.Body
noncomputable section
variable {K : Type*} [Field K] {P : Body K} {B : Subring K}

structure Step (P : Body K) (D : K → K) (a b c e : K) : Prop where
  law : Law D
  da : ∀ i, D (P.a i)=0
  db : ∀ i, D (P.b i)=0
  dx : D P.x=a
  dr : D P.r=b
  dy : D P.y=c
  dd : D P.d=e

variable {D : K → K} {a b c e : K}
namespace Step
variable (h : P.Step D a b c e)
include h
lemma plus (i) : D (P.ξ i)=P.a i*a+P.b i*b := by
  simp only [ξ,h.law.add,prodD h.law,h.da,h.db,h.dx,h.dr,zero_mul,zero_add]
lemma minus (i) : D (P.η i)=P.a i*c+P.b i*e := by
  simp only [η,h.law.add,prodD h.law,h.da,h.db,h.dy,h.dd,zero_mul,zero_add]
lemma Jplus (i) : D (P.Jξ i)=P.a i*b-P.b i*a := by
  simp only [Jξ,h.law.sub,prodD h.law,h.da,h.db,h.dx,h.dr,zero_mul,zero_add]
lemma Jminus (i) : D (P.Jη i)=P.a i*e-P.b i*c := by
  simp only [Jη,h.law.sub,prodD h.law,h.da,h.db,h.dy,h.dd,zero_mul,zero_add]
lemma zero {x y} (d : D x=y) (n : y≠0) : x≠0 := by
  intro z
  rw [z,h.law.zero] at d
  exact n d.symm
lemma zero_dot (i j) : D (P.dot i j)=0 := by
  simp only [dot,h.law.add,prodD h.law,h.da,h.db,zero_mul,mul_zero,add_zero]
lemma zero_det (i j) : D (P.det i j)=0 := by
  simp only [det,h.law.sub,prodD h.law,h.da,h.db,zero_mul,mul_zero,add_zero,sub_zero]

lemma linear (d : (∀ z∈B, D z=0))
    (na : D a=0) (nb : D b=0) (nc : D c=0) (ne : D e=0) :
    P.Inside B (track h.law).ratios := by
  let t := track h.law
  exact ⟨fun x m => t.fixed_ratio (x:=x) (d x m),t.shift_ratio h.dx na,
    t.shift_ratio h.dr nb,t.shift_ratio h.dy nc,t.shift_ratio h.dd ne,field_ratios _⟩
end Step

namespace Model
variable (M : P.Model B)
include M

lemma shift (a b c e : K) : ∃ D, P.Step D a b c e ∧ ∀ z∈B, D z=0 := by
  obtain ⟨D,d,s,x,r,y,t⟩ := M.free a b c e
  exact ⟨D,⟨d,fun i => s _ (M.a i),fun i => s _ (M.b i),x,r,y,t⟩,s⟩

lemma good : P.Good := by
  have xp (i) : P.ξ i≠0 := by
    obtain ⟨D,s,-⟩ := M.shift (P.a i) (P.b i) 0 0
    exact s.zero (s.plus i) (M.dot i i)
  have yp (i) : P.η i≠0 := by
    obtain ⟨D,s,-⟩ := M.shift 0 0 (P.a i) (P.b i)
    exact s.zero (s.minus i) (M.dot i i)
  obtain ⟨D,s,-⟩ := M.shift 1 0 0 1
  have xx := s.zero s.dx one_ne_zero
  have dd := s.zero s.dd one_ne_zero
  refine ⟨M.toShape,?_,xp,yp,?_,?_,?_,xx,dd,?_⟩
  · intro i z
    have n := mul_ne_zero (xp i) (yp i)
    rw [←M.sq,q,z,zero_mul] at n
    exact n rfl
  · intro i
    obtain ⟨_,u,-⟩ := M.shift (-P.b i) (P.a i) 0 0
    exact u.zero (u.Jplus i) (by simpa only [dot,mul_neg,sub_neg_eq_add] using M.dot i i)
  · intro i
    obtain ⟨_,u,-⟩ := M.shift 0 0 (-P.b i) (P.a i)
    exact u.zero (u.Jminus i) (by simpa only [dot,mul_neg,sub_neg_eq_add] using M.dot i i)
  · obtain ⟨D,u,-⟩ := M.shift 0 1 0 0
    have e : D P.inertia=P.d := by
      rw [inertia,u.law.add,prodD u.law,prodD u.law,u.dx,u.dr,u.dy,u.dd];ring
    exact u.zero e dd
  · obtain ⟨D,u,-⟩ := M.shift (P.b 1) (-P.a 1) 0 0
    intro e
    rw [M.sq,M.sq] at e
    have z := congrArg D e
    rw [prodD u.law,prodD u.law,u.plus,u.plus,u.minus,u.minus] at z
    apply mul_ne_zero (M.det 2 1 (by decide)) (yp 2)
    unfold det
    linear_combination z

end Model
end
end Three.ZPlane.Body
