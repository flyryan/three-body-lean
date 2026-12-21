module

public import LineVary.Test
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace LineVary
noncomputable section
open LineRadial PowerSeries Finset
variable {A K : Type} [CommRing A] [CommRing K]
variable {I : Type}

abbrev Biv (A : Type) [CommRing A] := Polynomial (Polynomial A)

def pin : A →+* Biv A := Polynomial.C.comp Polynomial.C
def width (A : Type) [CommRing A] : Biv A := Polynomial.X
def height (A : Type) [CommRing A] : Biv A := Polynomial.C Polynomial.X

def probe (f : Polynomial A →+* K) : Pair (Biv A) K where
  atV := f.comp Polynomial.constantCoeff
  slope := {
    toFun := fun p => f (p.coeff 1)
    map_zero' := by simp
    map_add' := by simp
  }
  mul p q := by
    change f ((p*q).coeff 1)=f (p.coeff 1)*f (q.coeff 0)+f (p.coeff 0)*f (q.coeff 1)
    rw [Polynomial.mul_coeff_one,map_add,map_mul,map_mul,add_comm]

variable (f : Polynomial A →+* K) (d : Table I A)

lemma read (b : Biv A) : (probe f).atV b=f (b.coeff 0) := rfl
lemma derivative (b : Biv A) : (probe f).slope b=f (b.coeff 1) := rfl
lemma read_pin (x : A) : (probe f).atV (pin x)=f (Polynomial.C x) := by simp [read,pin]
lemma fixed_pin (x : A) : (probe f).slope (pin x)=0 := by simp [derivative,pin]
lemma read_width : (probe f).atV (width A)=0 := by simp [read,width]
lemma vary_width : (probe f).slope (width A)=1 := by simp [derivative,width]
lemma read_height : (probe f).atV (height A)=f Polynomial.X := by simp [read,height]
lemma fixed_height : (probe f).slope (height A)=0 := by simp [derivative,height]

lemma table : push (probe f).atV (push pin d)=push (f.comp Polynomial.C) d := by
  simp only [push,read_pin,RingHom.comp_apply]

lemma constant : Fixed (probe f) (push pin d) :=
  ⟨fun i=>fixed_pin f (d.t i),fun i=>fixed_pin f (d.s i),
    fun i=>fixed_pin f (d.ax i),fun i=>fixed_pin f (d.ay i),fun i=>fixed_pin f (d.az i)⟩

end

end LineVary
