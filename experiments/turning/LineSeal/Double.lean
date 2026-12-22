module

public import LineDigits.Variable

@[expose] public section
namespace LineSeal
noncomputable section
open Polynomial LineDigits

/-! Two polynomial variables with independent bounds. We evaluate the
low-degree variable first, then the remaining polynomial in the site ratio. -/

def smallBase : ℕ := 2^896
def largeBase : ℕ := 2^16384

def low : N →+* W := evalRingHom (smallBase : W)
def both : N →+* ℤ := (evalRingHom (largeBase : ℤ)).comp low

structure Pair where
  p : N
  code : ℤ
  height : ℕ
  bound : ℕ
  exactCode : both p=code
  h : gn.wt p ≤ height
  b : gw.wt (low p) ≤ bound

namespace Pair

def check (a : Pair) : Bool :=
  a.code == 0 && a.height + 1 < smallBase && a.bound + 1 < largeBase

lemma detect {a : Pair} (h : a.check) : a.p=0 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  apply gw.detect (b:=smallBase) _ ((Nat.add_le_add_right a.h _).trans_lt h.1.2)
  change low a.p=0
  exact integers.detect (a.exactCode.trans h.1.1) ((Nat.add_le_add_right a.b _).trans_lt h.2)

instance : Add Pair where
  add a b := ⟨a.p+b.p,a.code+b.code,a.height+b.height,a.bound+b.bound,
     by rw [map_add,a.exactCode,b.exactCode],
     (gn.plus ..).trans (Nat.add_le_add a.h b.h),
     by rw [map_add];exact (gw.plus ..).trans (Nat.add_le_add a.b b.b)⟩

instance : Mul Pair where
  mul a b := ⟨a.p*b.p,a.code*b.code,a.height*b.height,a.bound*b.bound,
     by rw [map_mul,a.exactCode,b.exactCode],
     (gn.times ..).trans (Nat.mul_le_mul a.h b.h),
     by rw [map_mul];exact (gw.times ..).trans (Nat.mul_le_mul a.b b.b)⟩

instance : Neg Pair where
  neg a := ⟨-a.p,-a.code,a.height,a.bound,
     by rw [map_neg,a.exactCode],
     by rw [gn.neg];exact a.h,
     by rw [map_neg,gw.neg];exact a.b⟩

instance : Sub Pair := ⟨fun a b=>a+(-b)⟩

def lit (n : ℕ) : Pair := ⟨n,n,n,n,
   map_natCast both n,
   le_of_eq (Pack.wt_nat gn _),
   by rw [map_natCast,Pack.wt_nat]⟩

instance : NatCast Pair := ⟨lit⟩
instance (n : ℕ) : OfNat Pair n := ⟨lit n⟩

def power (a : Pair) : ℕ → Pair
  | 0=>1
  | n+1=>power a n*a

instance : Pow Pair ℕ := ⟨power⟩

def tilt : Pair :=
  ⟨X,smallBase,1,smallBase,by
    have h : low X=(smallBase:W):=eval_X
    exact (congrArg (fun z : W=>eval (largeBase:ℤ) z) h).trans (Pack.eval_cast ..),gnorm,gnorm'⟩
where
  gnorm : gn.wt X ≤ 1 := gw.norm_X.le
  gnorm' : gw.wt (low X) ≤ smallBase := by
    have e : low X=(smallBase:W):=eval_X
    rw [e,Pack.wt_nat]

def site : Pair :=
  ⟨C X,largeBase,1,1,by
      have h : low (C X)=X:=eval_C
      exact (congrArg (fun z : W=>eval (largeBase:ℤ) z) h).trans eval_X,
    ((gw.norm_C X).trans integers.norm_X).le,by
      have e : low (C X)=X:=eval_C
      rw [e];exact integers.norm_X.le⟩

variable {R : Type} [CommRing R]

def atPoint (r e : R) : N →+* R :=
  eval₂RingHom (eval₂RingHom (Int.castRingHom R) r) e

def read (r e : R) (v : Pair) : R := atPoint r e v.p

variable (r e : R)

@[simp] lemma read_tilt : read r e tilt=e := by
  change atPoint r e X = e
  simp [atPoint]
@[simp] lemma read_site : read r e site=r := by
  change atPoint r e (C X) = r
  simp [atPoint]
@[simp] lemma read_nat (i : ℕ) : read r e (i:Pair)=(i:R) := map_natCast (atPoint r e) i
@[simp] lemma read_zero : read r e 0=0 := (read_nat r e 0).trans (Nat.cast_zero)
@[simp] lemma read_one : read r e 1=1 := (read_nat r e 1).trans (Nat.cast_one)
@[simp] lemma read_lit (i : ℕ) : read r e (lit i)=(i:R) := read_nat r e i
@[simp] lemma read_num (i : ℕ) : read r e (OfNat.ofNat i : Pair)=(i:R) := read_nat r e i
@[simp] lemma read_add (a b : Pair) : read r e (a+b)=read r e a+read r e b :=
  map_add (atPoint r e) a.p b.p
@[simp] lemma read_mul (a b : Pair) : read r e (a*b)=read r e a*read r e b :=
  map_mul (atPoint r e) a.p b.p
@[simp] lemma read_neg (a : Pair) : read r e (-a)= -read r e a :=
  map_neg (atPoint r e) a.p
@[simp] lemma read_sub (a b : Pair) : read r e (a-b)=read r e a-read r e b :=
  (read_add r e a (-b)).trans (by rw [read_neg,sub_eq_add_neg])
@[simp] lemma read_pow (a : Pair) (i : ℕ) : read r e (a^i)=read r e a^i := by
  induction i with
  | zero => change read r e (1:Pair)=_; simp
  | succ i ih =>
    change read r e (a^i*a)=_
    rw [read_mul,ih,pow_succ]

lemma checked {a b : Pair} (h : (a-b).check) : read r e a=read r e b := by
  apply sub_eq_zero.mp
  rw [← read_sub,read,detect h,map_zero]

end Pair

end

end LineSeal
