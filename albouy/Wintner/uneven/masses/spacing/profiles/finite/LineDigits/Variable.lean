module

public import LineDigits.Tower

@[expose] public section
namespace LineDigits
open Polynomial

noncomputable section
namespace Pack
def pack (p : K) (q : N) (u : W) (c r s t : ℕ)
    (f : eval (xbase:N) p=q) (g : eval (ybase:W) q=u) (h : eval (zbase:ℤ) u=c)
    (i : gk.wt p=r) (j : gn.wt q=s) (l : gw.wt u=t) : Pack := by
  have x : ex p=q:=f
  have y : ey p=u:=(congrArg (fun a : N=>eval (ybase:W) a) f).trans g
  have z : ez p=c:=(congrArg (fun a : W=>eval (zbase:ℤ) a) y).trans h
  exact ⟨p,c,r,s,t,z,i.le,by rw [x,j],by rw [y,l]⟩

lemma eval_cast {A : Type} [CommRing A] (a : A) (n : ℕ) :
    eval a (n:A[X])=n := map_natCast (evalRingHom a) n

def k : Pack := pack X xbase xbase xbase 1 xbase xbase
  eval_X (eval_cast ..) (eval_cast ..) gn.norm_X (wt_nat ..) (wt_nat ..)

def n : Pack := pack (C X) X ybase ybase 1 1 ybase
  eval_C eval_X (eval_cast ..) ((gn.norm_C X).trans gw.norm_X) gw.norm_X (wt_nat ..)

def w : Pack := pack (C (C X)) (C X) X zbase 1 1 1
  eval_C eval_C eval_X ((gn.norm_C _).trans ((gw.norm_C X).trans integers.norm_X))
  ((gw.norm_C X).trans integers.norm_X) integers.norm_X

variable {R : Type} [CommRing R]

def atPoint (x y z : R) : K →+* R :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom (Int.castRingHom R) z) y) x

def read (x y z : R) (v : Pack) : R := atPoint x y z v.p

variable (x y z : R)

@[simp] lemma read_k : read x y z k=x := by
  change atPoint x y z X = x
  simp [atPoint]
@[simp] lemma read_n : read x y z n=y := by
  change atPoint x y z (C X) = y
  simp [atPoint]
@[simp] lemma read_w : read x y z w=z := by
  change atPoint x y z (C (C X)) = z
  simp [atPoint]
@[simp] lemma read_nat (i : ℕ) : read x y z (i:Pack)=(i:R) :=
  map_natCast (atPoint x y z) i
@[simp] lemma read_lit (i : ℕ) : read x y z (lit i)=(i:R) := read_nat x y z i
@[simp] lemma read_num (i : ℕ) : read x y z (OfNat.ofNat i : Pack)=(i:R) := read_nat x y z i
@[simp] lemma read_plus (a b : Pack) : read x y z (a+b)=read x y z a+read x y z b :=
  map_add (atPoint x y z) a.p b.p
@[simp] lemma read_mul (a b : Pack) : read x y z (a*b)=read x y z a*read x y z b :=
  map_mul (atPoint x y z) a.p b.p
@[simp] lemma read_neg (a : Pack) : read x y z (-a)= -read x y z a :=
  map_neg (atPoint x y z) a.p
lemma checked {a : Pack} (h : a.check) : read x y z a=0 := by
  rw [read,zero_of_check h,map_zero]

end Pack
end

end LineDigits
