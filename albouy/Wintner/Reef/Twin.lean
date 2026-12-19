module

public import Reef.Sheets

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

/-- Adjunction of a chosen sheet for a square root. -/
def Twin (R : Graph) (t : ps) (z : TT) : Graph := fun f y =>
  ∃ a v h w, R a v ∧ R h w ∧ f=a+h*t ∧ y=v+w*z

variable {b : ℂ} {R : Graph} {t l f g a : ps} {z v y w : TT}
namespace Twin
variable (u : Tape b R) (j : R (t*t) (z*z))
include u

lemma le (t : ps) (z : TT) : R ≤ Twin R t z := by
  intro a v h
  exact ⟨a,v,0,0,h,u.zero,by ring,by ring⟩

lemma root (t : ps) (z : TT) : Twin R t z t z :=
  ⟨0,0,1,1,u.zero,u.one,by ring,by ring⟩

lemma add (p : Twin R t z a v) (q : Twin R t z f y) : Twin R t z (a+f) (v+y) := by
  obtain ⟨_,_,_,_,d,k,rfl,rfl⟩ := p
  obtain ⟨_,_,_,_,i,h,rfl,rfl⟩ := q
  exact ⟨_,_,_,_,u.add d i,u.add k h,by ring,by ring⟩

lemma neg (p : Twin R t z a v) : Twin R t z (-a) (-v) := by
  obtain ⟨_,_,_,_,d,k,rfl,rfl⟩ := p
  exact ⟨_,_,_,_,u.neg d,u.neg k,by ring,by ring⟩

include j in
lemma mul (p : Twin R t z a v) (q : Twin R t z f y) : Twin R t z (a*f) (v*y) := by
  obtain ⟨_,_,_,_,d,k,rfl,rfl⟩ := p
  obtain ⟨_,_,_,_,i,h,rfl,rfl⟩ := q
  exact ⟨_,_,_,_,u.add (u.mul d i) (u.mul (u.mul k h) j),
    u.add (u.mul k i) (u.mul d h),by ring,by ring⟩

lemma missing (h : Dom R l) (e : δ t=l*t) (o : ¬Dom R t)
    (x : Dom R a) (p : Dom R (a*t)) : a=0 := by
  by_contra g
  exact o (u.clear h u.nil (by rw [e,add_zero]) x g p)

include j in
lemma tape (d : R l y) (e : δ t=l*t) (o : ¬Dom R t) (h : Along z (y*z)) :
    Tape b (Twin R t z) := by
  refine ⟨fun r => le u _ _ _ _ (u.lit r),le u _ _ _ _ u.ind,add u,neg u,mul u j,?_,?_,?_⟩
  · rintro _ _ ⟨a,v,c,w,k,i,rfl,rfl⟩
    obtain ⟨_,p,r⟩ := u.feed k
    obtain ⟨_,q,s⟩ := u.feed i
    rw [map_add,Derivation.leibniz,e,smul_eq_mul,smul_eq_mul,add_comm (c*_),
      mul_comm t]
    exact ⟨_,add u (le u _ _ _ _ p) (add u (mul u j (le u _ _ _ _ q) (root u _ _))
      (mul u j (le u _ _ _ _ i) (mul u j (le u _ _ _ _ d) (root u _ _)))),r.add (s.mul h)⟩
  · rintro _ ⟨a,v,c,w,k,i,x,rfl⟩
    have zc := missing u (show Dom R l from ⟨_,d⟩) e o (show Dom R c from ⟨_,i⟩)
      (show Dom R (c*t) from (by
        rw [eq_neg_of_add_eq_zero_right x.symm]; exact ⟨_,u.neg k⟩))
    rw [zc,zero_mul,add_zero] at x
    rw [zc] at i
    rw [←x] at k
    simpa only [zero_mul,zero_add] using (u.sound k).add ((u.sound i).mul (Same.refl z))
  · rintro I m _ ⟨_,a,v,c,w,k,i,rfl,rfl⟩ n r
    have cn : a-c*t≠0 := by
      intro p
      have q := sub_eq_zero.mp p
      have zc := missing u (show Dom R l from ⟨_,d⟩) e o (show Dom R c from ⟨_,i⟩)
        (show Dom R (c*t) from (by rw [←q];exact ⟨_,k⟩))
      exact n (by rw [q,zc];ring)
    have v' : Dom (Twin R t z) (a-c*t) :=
      ⟨_,a,v,_,_,k,u.neg i,by rw [neg_mul,sub_eq_add_neg],rfl⟩
    apply u.simple (m.mono (le u t z)) _ (mul_ne_zero cn n) (m.mul v' r)
    rw [show (a-c*t)*(a+c*t)=a*a-c*c*(t*t) by ring]
    exact ⟨_,u.sub (u.mul k k) (u.mul (u.mul i i) j)⟩
end Twin

end Reef
