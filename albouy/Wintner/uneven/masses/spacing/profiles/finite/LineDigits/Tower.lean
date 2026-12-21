module

public import LineDigits.Product

@[expose] public section
namespace LineDigits
open Polynomial

/- The three radices are deliberately independent. The proof uses a height
bound at each stage. No inference about the order of an individual monomial
in a multivariate expansion enters the test. -/
def xbase : ℕ := 2^224
def ybase : ℕ := 2^4096
def zbase : ℕ := 2^34000

abbrev W := ℤ[X]
abbrev N := W[X]
abbrev K := N[X]

noncomputable section
def gw := integers.polynomial
def gn := gw.polynomial
def gk := gn.polynomial
def ex : K →+* N := evalRingHom (xbase : N)
def ey : K →+* W := (evalRingHom (ybase : W)).comp ex
def ez : K →+* ℤ := (evalRingHom (zbase : ℤ)).comp ey

structure Pack where
  p : K
  code : ℤ
  r : ℕ
  s : ℕ
  t : ℕ
  exactCode : ez p=code
  rx : gk.wt p ≤ r
  sy : gn.wt (ex p) ≤ s
  tz : gw.wt (ey p) ≤ t

namespace Pack

def check (a : Pack) : Bool :=
  a.code == 0 && a.r + 1 < xbase && a.s + 1 < ybase && a.t + 1 < zbase

lemma zero_of_check {a : Pack} (h : a.check) : a.p=0 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  apply gn.detect (b:=xbase) _ ((Nat.add_le_add_right a.rx _).trans_lt h.1.1.2)
  change ex a.p=0
  apply gw.detect (b:=ybase) _ ((Nat.add_le_add_right a.sy _).trans_lt h.1.2)
  change ey a.p=0
  exact integers.detect (a.exactCode.trans h.1.1.1) ((Nat.add_le_add_right a.tz _).trans_lt h.2)

instance : Add Pack where
  add a b := ⟨a.p+b.p,a.code+b.code,a.r+b.r,a.s+b.s,a.t+b.t,
     by rw [map_add,a.exactCode,b.exactCode],
     (gk.plus ..).trans (Nat.add_le_add a.rx b.rx),
     by rw [map_add];exact (gn.plus ..).trans (Nat.add_le_add a.sy b.sy),
     by rw [map_add];exact (gw.plus ..).trans (Nat.add_le_add a.tz b.tz)⟩

instance : Mul Pack where
  mul a b := ⟨a.p*b.p,a.code*b.code,a.r*b.r,a.s*b.s,a.t*b.t,
     by rw [map_mul,a.exactCode,b.exactCode],
     (gk.times ..).trans (Nat.mul_le_mul a.rx b.rx),
     by rw [map_mul];exact (gn.times ..).trans (Nat.mul_le_mul a.sy b.sy),
     by rw [map_mul];exact (gw.times ..).trans (Nat.mul_le_mul a.tz b.tz)⟩

instance : Neg Pack where
  neg a := ⟨-a.p,-a.code,a.r,a.s,a.t,
     by rw [map_neg,a.exactCode],
     by rw [gk.neg];exact a.rx,
     by rw [map_neg,gn.neg];exact a.sy,
     by rw [map_neg,gw.neg];exact a.tz⟩

lemma wt_nat {R : Type} [CommRing R] (v : Gauge R) (n : ℕ) : v.wt n=n := by
  simpa only [mul_one,v.one] using v.scalar n 1

def lit (n : ℕ) : Pack := ⟨n,n,n,n,n,
   map_natCast ez n,
   le_of_eq (wt_nat gk _),
   by rw [map_natCast,wt_nat],
   by rw [map_natCast,wt_nat]⟩

instance : NatCast Pack := ⟨lit⟩

instance (n : ℕ) : OfNat Pack n := ⟨lit n⟩

end Pack
end

end LineDigits
