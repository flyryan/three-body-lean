module

public import Reef.Adjoin

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

variable {b : ℂ} {R : Graph} {t f h a g : ps} {z v y w : TT} {n : ℕ}
namespace Extend
variable (u : Tape b R)

lemma le (R : Graph) (t : ps) (z : TT) : R ≤ Extend R t z :=
  fun _ _ h => ⟨_,Pair.initial _ _ h⟩

include u
lemma add (p : Extend R t z f v) (q : Extend R t z g w) :
    Extend R t z (f+g) (v+w) := by
  obtain ⟨n,r⟩ := p
  obtain ⟨m,s⟩ := q
  exact ⟨n+m, (r.grow u (Nat.le_add_right n m)).add u (s.grow u (Nat.le_add_left m n))⟩

lemma mul (p : Extend R t z f v) (q : Extend R t z g w) :
    Extend R t z (f*g) (v*w) := by
  obtain ⟨_,r⟩ := p
  obtain ⟨_,s⟩ := q
  induction r with
  | empty => rw [zero_mul,zero_mul]; exact le _ _ _ _ _ u.zero
  | @push a f h v n l aux ih =>
    rw [add_mul,mul_assoc,add_mul,mul_assoc]
    refine add u ?_ ih
    suffices j : Extend R t z (t^n*g) (z^n*w) from j.imp fun _ k => k.scale u l
    clear ih aux
    induction n with
    | zero => rw [pow_zero,pow_zero,one_mul,one_mul];exact ⟨_,s⟩
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      obtain ⟨_,r⟩ := ih
      exact ⟨_,r.shift u⟩

lemma elt (t : ps) (z : TT) : Extend R t z t z := by
  simpa using (show Extend R t z (t*1) (z*1) from ⟨_,(Pair.initial t z u.one).shift u⟩)

def Live (R : Graph) (a : ps) (y : TT) : Prop :=
  R a y ∧ ∃ v, R (δ a) v ∧ Along y v

lemma live (t : ps) (z : TT) (j : R a y) : Live (Extend R t z) a y := by
  obtain ⟨q,d,f⟩ := u.feed j
  exact ⟨le _ _ _ _ _ j,_,le _ _ _ _ _ d,f⟩

lemma live_add (l : Live (Extend R t z) a y) (j : Live (Extend R t z) f v) :
    Live (Extend R t z) (a+f) (y+v) := by
  obtain ⟨e,_,k,i⟩ := l
  obtain ⟨r,_,c,h⟩ := j
  rw [Live,map_add]
  exact ⟨add u e r,_,add u k c,i.add h⟩

lemma live_mul (l : Live (Extend R t z) a y) (j : Live (Extend R t z) f v) :
    Live (Extend R t z) (a*f) (y*v) := by
  obtain ⟨e,_,k,i⟩ := l
  obtain ⟨r,_,c,h⟩ := j
  rw [Live,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_comm,mul_comm f]
  exact ⟨mul u e r,_,add u (mul u k r) (mul u e c),i.mul h⟩

lemma tape (d : New R t) (j : R (δ t) y) (i : Along z y) : Tape b (Extend R t z) := by
  refine ⟨fun r => le _ _ _ _ _ (u.lit r),le _ _ _ _ _ u.ind,add u,?_,mul u,?_,?_,?_⟩
  · rintro a v ⟨n,g⟩
    exact ⟨_,g.neg u⟩
  · rintro a v ⟨n,g⟩
    suffices e : Live (Extend R t z) a v from e.2
    induction g with
    | empty => exact live u _ _ u.zero
    | @push a f v w n k aux ih =>
      refine live_add u (live_mul u (live u _ _ k) ?_) ih
      clear ih aux
      induction n with
      | zero => rw [pow_zero,pow_zero]; exact live u _ _ u.one
      | succ n ih =>
        rw [pow_succ,pow_succ]
        exact live_mul u ih ⟨elt u _ _,_,le _ _ _ _ _ j,i⟩
  · rintro v ⟨n,g⟩
    exact g.sound u d rfl
  · rintro I k a ⟨v,n,g⟩ h l
    exact d.simple u (k.mono (le _ _ _)) g.budget h l

end Extend

end Reef
