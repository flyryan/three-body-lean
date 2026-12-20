module

public import LineSeries.Algebra

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R]
variable {d : Seed R} {p q : Tape R} {c : Col}

variable {a b e : R} {K W B Z Y : Pairs R} {X U V T : Vec R}

/-! The leading two terms of an edge. The scalar coefficients are the same
on all six edges. No inverse of the common scale is required. -/

def Layer (e : R) (W K Z : Pairs R) : Prop :=
  ∃ r s : R, ∃ h : Pairs R, ∀ i j : Label, i≠j →
    Z i j=K i j*(r+e*s*W i j)+e^2*h i j

namespace Layer

lemma self (e : R) (W K : Pairs R) : Layer e W K K :=
  ⟨1,0,0,fun _ _ _=>by simp⟩

lemma zero (e : R) (W K : Pairs R) : Layer e W K 0 :=
  ⟨0,0,0,fun _ _ _=>by simp⟩

lemma add (f : Layer e W K Z) (g : Layer e W K Y) : Layer e W K (Z+Y) := by
  obtain ⟨r,s,h,p⟩:=f
  obtain ⟨r',s',h',q⟩:=g
  refine ⟨r+r',s+s',h+h',fun i j d=>?_⟩
  simp only [Pi.add_apply,p i j d,q i j d]
  ring

lemma scale (f : Layer e W K Z) (a : R) : Layer e W K (a • Z) := by
  obtain ⟨r,s,h,p⟩:=f
  refine ⟨a*r,a*s,a • h,fun i j d=>?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,p i j d]
  ring

lemma mul (f : Layer e W K Z) (g : Layer e W B Y) : Layer e W (K*B) (Z*Y) := by
  obtain ⟨r,s,h,p⟩:=f
  obtain ⟨r',s',h',q⟩:=g
  refine ⟨r*r',r*s'+s*r',fun i j=>K i j*B i j*s*s'*(W i j)^2+
      h i j*Y i j+K i j*(r+e*s*W i j)*h' i j, fun i j d=>?_⟩
  simp only [Pi.mul_apply,p i j d,q i j d]
  ring

lemma congr (f : Layer e W K Z)
    (h : ∀ i j : Label, i≠j → K i j=B i j) (g : ∀ i j : Label, i≠j → Z i j=Y i j) :
    Layer e W B Y := by
  obtain ⟨r,s,v,p⟩:=f
  exact ⟨r,s,v,fun i j d=>by rw [←h i j d,←g i j d,p i j d]⟩

lemma sum {ι : Type} (v : ι→Pairs R) (S : Finset ι)
    (h : ∀ i∈S, Layer e W K (v i)) : Layer e W K (∑ i∈S, v i) := by
  induction S using Finset.induction_on with
  | empty => rw [sum_empty];exact zero ..
  | @insert x t ht ih =>
    rw [sum_insert ht]
    exact (h x (mem_insert_self ..)).add
      (ih (fun i gi=>h i (mem_insert_of_mem gi)))

end Layer

def Tube (e : R) (X T V : Vec R) : Prop :=
  ∃ r s : R, ∃ H : Vec R, V=r • X+(e*s) • T+e^2 • H

namespace Tube
lemma axis (e : R) (X T : Vec R) : Tube e X T X := ⟨1,0,0,by simp⟩
lemma zero (e : R) (X T : Vec R) : Tube e X T 0 := ⟨0,0,0,by simp⟩
lemma side (e : R) (X T : Vec R) : Tube e X T (e • T) := ⟨0,1,0,by simp⟩
lemma add (u : Tube e X T U) (v : Tube e X T V) : Tube e X T (U+V) := by
  obtain ⟨r,s,h,rfl⟩:=u
  obtain ⟨r',s',h',rfl⟩:=v
  exact ⟨r+r',s+s',h+h',by module⟩
lemma scale (u : Tube e X T U) (a : R) : Tube e X T (a • U) := by
  obtain ⟨r,s,h,rfl⟩:=u
  exact ⟨a*r,a*s,a • h,by module⟩
lemma small (e : R) (X T V : Vec R) : Tube e X T (e^2 • V) := ⟨0,0,V,by simp⟩
end Tube

end LineSeries
