module

public import LineRadial.View

@[expose] public section
namespace LineRadial
noncomputable section
open LineScale PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {A : Type} [CommRing A]

structure Flight (I A : Type) [CommRing A] where
  u : Triple A⟦X⟧
  m : Triple A⟦X⟧
  z : Triple A⟦X⟧
  f : I → A⟦X⟧

def Advance (v b : A⟦X⟧) : Prop := ∀ i : ℕ, 0 < i →
  2 * (i:A) * (i+1) * coeff (i+1) v =
    (2-i*((i:A)-1))*coeff i v + 2*coeff i b

def Seed (v : A⟦X⟧) (x y : A) : Prop := coeff 0 v=x ∧ coeff 1 v=y

structure Start (q : Flight I A) (k : A) : Prop where
  ux : Seed q.u.x k 0
  uy : Seed q.u.y 0 0
  uz : Seed q.u.z 0 0
  mx : Seed q.m.x 0 0
  my : Seed q.m.y 0 k
  mz : Seed q.m.z 0 0
  zx : Seed q.z.x 0 k
  zy : Seed q.z.y 0 0
  zz : Seed q.z.z 0 0
  f (i : I) : coeff 0 (q.f i)=k

structure Drive (d : Table I A) (u : Triple A⟦X⟧) (b : I → A⟦X⟧) : Prop where
  x : Advance u.x (scan d.ax b)
  y : Advance u.y (scan d.ay b)
  z : Advance u.z (scan d.az b)

def rad (d : Table I A) (q : Flight I A) (r w : A) (i : I) :=
  lane d q.u i ^ 2 + C r * lane d q.m i ^ 2 + C w * lane d q.z i ^ 2

def load (d : Table I A) (q : Flight I A) (u : Triple A⟦X⟧) (i : I) :=
  lane d u i * q.f i

structure Base (d : Table I A) (q : Flight I A) (r w : A) : Prop extends Start q 1 where
  rule (i : I) : (rad d q r w i)^3 * (q.f i)^2 = 1
  du : Drive d q.u (load d q q.u)
  dm : Drive d q.m (load d q q.m)
  dz : Drive d q.z (load d q q.z)

/-- Only the squared weight r varies, at r=0. -/
def delta (d : Table I A) (q b : Flight I A) (w : A) (i : I) :=
  2*lane d q.u i*lane d b.u i + lane d q.m i ^ 2 +
  2*C w * lane d q.z i * lane d b.z i

def change (d : Table I A) (q b : Flight I A) (u v : Triple A⟦X⟧) (i : I) :=
  lane d v i * q.f i + lane d u i * b.f i

structure Tangent (d : Table I A) (q b : Flight I A) (w : A) : Prop extends Start b 0 where
  rule (i : I) : (3*rad d q 0 w i ^ 2 * delta d q b w i)*q.f i ^ 2 +
    rad d q 0 w i ^ 3*(2*q.f i*b.f i)=0
  du : Drive d b.u (change d q b q.u b.u)
  dz : Drive d b.z (change d q b q.z b.z)

omit [CharZero K] in
lemma Advance.cleared {v b : K⟦X⟧} (g : Advance v b) {i : ℕ} (h : 0 < i)
    (u : coeff i v=0) (e : coeff i b=0)
    (a : 2*(i:K)*(i+1) ≠ 0) : coeff (i+1) v=0 := by
  have p:=g i h
  rw [u,e,mul_zero,mul_zero,add_zero] at p
  exact (mul_eq_zero.mp p).resolve_left a

lemma Advance.step {v b : K⟦X⟧} (g : Advance v b) {i : ℕ} (h : 0 < i) :
    coeff (i+1) v=kick (row v) (row b) i := by
  have e : (i:K)≠0:=Nat.cast_ne_zero.mpr h.ne'
  have f : (i:K)+1≠0:=by exact_mod_cast (show i+1≠0 by omega)
  rw [kick,drag,row,row]
  field_simp
  rw [←g i h];ring1

end

end LineRadial
