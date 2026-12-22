module

public import LineSeal.Cone

@[expose] public section
namespace LineSeal
noncomputable section
open Pair

/-! Positive sign certificates use the same arithmetic for the cleared
edge readings and for the positive expansion on each range. -/

def coeff : ℤ → Pair
  | .ofNat n => Pair.lit n
  | .negSucc n => -(Pair.lit (n+1))

def poly (z : Pair) : List ℤ → Pair
  | [] => 0
  | c::cs => coeff c+z*poly z cs

def columns : List (List ℤ) → Pair
  | [] => 0
  | row::rows => poly site row+tilt*columns rows

def margin : Pair := 2+5*site+4*site^2-site^3-2*site^4-site^5

structure Range where
  a : Pair
  b : Pair
  v : Pair
  w : Pair
  scale : Pair
  interior : Bool

def wide : Range := ⟨site,3-2*site,site^2*tilt^2-1,1,site,true⟩

def core : Range :=
  ⟨7*site-3,3-2*site,(site+2)^2*tilt^2,1-(site+2)^2*tilt^2,site+2,false⟩

def tip : Range :=
  ⟨site,3-7*site,(site+2)^2*tilt^2,1-(site+2)^2*tilt^2,site+2,true⟩

variable {r e : ℝ}
local notation "R" => Pair.read r e

@[simp] lemma read_num_2 : R 2=(2:ℝ) := by
  change R (Pair.lit 2)=_
  rw [read_lit]
  norm_num

@[simp] lemma read_num_3 : R 3=(3:ℝ) := by
  change R (Pair.lit 3)=_
  rw [read_lit]
  norm_num

@[simp] lemma read_num_7 : R 7=(7:ℝ) := by
  change R (Pair.lit 7)=_
  rw [read_lit]
  norm_num

structure Inside (r e : ℝ) (c : Range) : Prop where
  left : 0≤Pair.read r e c.a
  right : 0<Pair.read r e c.b
  first : 0<Pair.read r e c.v
  second : 0<Pair.read r e c.w
  weight : 0<Pair.read r e margin
  lo : c.interior=true → 0<Pair.read r e c.a
  size : 0<Pair.read r e c.scale

def Range.verify (c : Range) (f : Pair) (k n : ℕ) (t : Table) : Bool :=
  0 < k && bright c.interior t &&
  ((Pair.lit k*c.scale^n*f) - net c.a c.b c.v c.w margin t).check

lemma Inside.test {c : Range} (h : Inside r e c) {f : Pair} {k n : ℕ} {t : Table}
    (b : c.verify f k n t) : 0 < R f := by
  simp only [Range.verify, Bool.and_eq_true,decide_eq_true_eq] at b
  have p := net_pos h.left h.right h.first h.second h.weight h.lo b.1.2
  rw [← checked r e b.2,read_mul,read_mul,read_lit,read_pow] at p
  exact pos_of_mul_pos_right p (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h.size.le _))

structure Domain (r e : ℝ) : Prop where
  pos : 0<r
  below : r<3/2
  fuel : 0<Pair.read r e margin
  ne : e≠0

lemma Domain.wider (h : Domain r e) (v : 1<r^2*e^2) : Inside r e wide := by
  have a:=h.pos
  have b:=h.below
  refine ⟨?_,?_,?_,?_,h.fuel,?_,?_⟩ <;> norm_num [wide] <;> linarith

lemma Domain.central (h : Domain r e) (p : (r+2)^2*e^2<1) (g : 3/7≤r) :
    Inside r e core := by
  have a:=h.pos
  have b:=h.below
  have u:=h.ne
  refine ⟨?_,?_,?_,?_,h.fuel,?_,?_⟩ <;> norm_num [core] <;> first | linarith | positivity

lemma Domain.small (h : Domain r e) (p : (r+2)^2*e^2<1) (g : r<3/7) :
    Inside r e tip := by
  have a:=h.pos
  have u:=h.ne
  refine ⟨?_,?_,?_,?_,h.fuel,?_,?_⟩ <;> norm_num [tip] <;> first | linarith | positivity

end

end LineSeal
