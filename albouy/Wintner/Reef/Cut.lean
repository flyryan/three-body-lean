module

public import Reef.Budget

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

variable {b : ℂ} {R : Graph} {t f h a g : ps} {n : ℕ}

lemma ratio (k : a≠0) (z : a*δ f- f*δ a=0) : ∃r : ℝ, f = pc r*a := by
  apply Foam.proportional k
  unfold Foam.tick
  rw [mul_left_comm a,mul_left_comm f,←mul_sub,z,mul_zero]

structure New (R : Graph) (t : ps) : Prop where
  base : Dom R (δ t)
  out : ¬Dom R t

namespace New
variable (u : Tape b R) (d : New R t)
include u d

lemma coeff (k : Dom R a) (ka : a≠0) (m : Dom R h) (n : ℕ) :
    a*(δ h) - h*(δ a) + ((n:ps)+1)*a^2*δ t ≠ 0 := by
  intro r
  obtain ⟨s,hs⟩ := ratio (f:=h+((n:ps)+1)*a*t) ka (by
    rw [map_add,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      smul_eq_mul,map_add,PowerSeries.derivative_one,Derivation.map_natCast]
    linear_combination r)
  have p : ((n:ps)+1)≠0 := by
    rw [←map_natCast pc,←map_one pc,←map_add]
    exact fun e => (by exact_mod_cast Nat.succ_ne_zero n : (n:ℝ)+1≠0)
      (PowerSeries.C_injective (e.trans (map_zero pc).symm))
  exact d.out (u.primitive d.base (u.times (u.plus (Below.nat u n) u.unit) k)
    (mul_ne_zero p ka) (by rw [eq_sub_of_add_eq' hs]; exact u.minus (u.times (u.scalar _) k) m))

/-- Lower degree by one, keeping its new leading coefficient nonzero. -/
lemma cut (k : Dom R a) (ka : a≠0) (p : Below R t (n+1) g) :
    ∃ b r, Dom R b ∧ b≠0 ∧ Below R t n r ∧
      a*δ (a*t^(n+1)+g) - δ a*(a*t^(n+1)+g)=b*t^n+r := by
  obtain ⟨h,f,m,v,rfl⟩ := p.prev
  let b := a*(δ h) - h*(δ a)+((n:ps)+1)*a^2*δ t
  refine ⟨b, a*((δ (h*t^n)-δ h*t^n)+δ f)-δ a*f,?_,d.coeff u k ka m n,?_,?_⟩
  · exact u.plus (u.minus (u.times k (u.prime m)) (u.times m (u.prime k)))
      (u.times (u.times (u.plus (Below.nat u n) u.unit) (by
        rw [pow_two];exact u.times k k)) d.base)
  · exact ((((Below.step u d.base m n).add u (v.diff u d.base)).scale u k).sub u
      (v.scale u (u.prime k)))
  · unfold b
    rw [map_add,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz_pow]
    simp only [Nat.add_sub_cancel,smul_eq_mul,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring

lemma propagate {I : ps → Prop} (r : Tests R I) (k : Dom R a) (ka : a≠0)
    (p : Below R t n g) (i : I (a*t^n+g)) : I 1 := by
  induction n generalizing a g with
  | zero =>
    rw [p.small,pow_zero,mul_one,add_zero] at i
    exact u.simple r k ka i
  | succ n ih =>
    obtain ⟨c,w,j,q,z,e⟩ := d.cut u k ka p
    have y := r.add (r.mul k (r.der i)) (r.mul (u.opp (u.prime k)) i)
    rw [neg_mul,←sub_eq_add_neg,e] at y
    exact ih j q z y

lemma independent (k : Dom R a) (ka : a≠0) (p : Below R t n g) : a*t^n+g≠0 := by
  intro j
  have r : Tests R (· = 0) := by
    constructor
    · rintro x y rfl rfl;exact add_zero _
    · rintro x y _ rfl;exact mul_zero _
    · rintro x rfl;exact map_zero _
  exact one_ne_zero (d.propagate u r k ka p j : (1:ps)=0)

lemma simple {I : ps → Prop} (r : Tests R I) (p : Below R t n f) (w : f≠0)
    (i : I f) : I 1 := by
  induction p with
  | empty => exact (w rfl).elim
  | @push a f n j h ih =>
    by_cases z : a=0
    · rw [z,zero_mul,zero_add] at w i
      exact ih w i
    exact d.propagate u r j z h i

end New

namespace New
variable (u : Tape b R) (d : New R t)
include u d

lemma lead (k : Dom R a) (p : Below R t (n+1) g)
    (h : Dom R (δ (a*t^(n+1)+g))) : δ a=0 := by
  by_contra w
  have v := ((Below.step u d.base k (n+1)).add u (p.diff u d.base)).sub u
    ((Below.plug u t h).grow u (Nat.succ_pos n))
  exact d.independent u (u.prime k) w v (by rw [map_add];ring)

lemma low (p : Below R t n f) (h : Dom R (δ f)) :
    ∃ r : ℝ, Dom R (f-pc r*t) := by
  induction p with
  | empty => exact ⟨0,by rw [map_zero,zero_mul,sub_zero];exact u.nil⟩
  | @push a g n k j ih =>
    by_cases w : a=0
    · rw [w,zero_mul,zero_add] at h ⊢
      exact ih h
    cases n with
    | zero =>
      rw [pow_zero,mul_one] at h ⊢
      have p := j.small
      exact ⟨0,by rw [map_zero,zero_mul,sub_zero,p,add_zero];exact k⟩
    | succ n =>
      have t' := d.lead u k j h
      cases n with
      | zero =>
        obtain ⟨c,e⟩ := ratio (f:=a) (show (1:ps) ≠ 0 from one_ne_zero)
          (by rw [t',PowerSeries.derivative_one];ring)
        refine ⟨c,?_⟩
        rw [e,mul_one,pow_one,add_sub_cancel_left]
        exact j.here
      | succ n =>
        obtain ⟨m,r,k',p',l',e'⟩ := d.cut u k w j
        have l := l'.sub u ((Below.plug u t (u.times k h)).grow u (Nat.succ_pos n))
        exfalso
        exact d.independent u k' p' l (by rw [t',zero_mul,sub_zero] at e';linear_combination -e')

end New

end Reef
