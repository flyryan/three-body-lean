module

public import Foam.Twice

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
variable {i j : Profile} {a b f g w : ps}
local notation "χ" => (algebraMap ℝ ℂ)

variable {c d : ℝ} {z : ps}
def First (z f : ps) (c : ℝ) :=
  ∃ b, PowerSeries.constantCoeff b=0 ∧ δ b=f ∧ Count z b c

def Twice (f : ps) := ∃ b, Stack b ∧ δ (δ b)=f

lemma First.result (k : First z f c) (x : δ g=f) (e : PowerSeries.constantCoeff g=0) :
    Count z g c := by
  obtain ⟨b,l,h,u⟩ := k
  rwa [PowerSeries.derivative.ext (x.trans h.symm) (e.trans l.symm)]

lemma First.scale (k : First z f c) (r : ℝ) : First z (pc r*f) (r*c) := by
  obtain ⟨b,l,h,u⟩ := k
  refine ⟨_,by rw [_root_.map_mul,l,mul_zero],?_,u.scale r⟩
  simp only [Derivation.leibniz,smul_eq_mul,h,PowerSeries.derivative_C,mul_zero,add_zero]

lemma First.sum {ι : Type} (s : Finset ι) {u : ι → ps} {v : ι → ℝ}
    (k : ∀ i∈s, First z (u i) (v i)) : First z (∑ i∈s,u i) (∑ i∈s,v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨0,map_zero _,map_zero _,Count.zero _⟩
  | @insert j s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    obtain ⟨a,ta,da,ma⟩ := k j (Finset.mem_insert_self _ _)
    obtain ⟨b,tb,db,mb⟩ := ih fun l p => k l (Finset.mem_insert_of_mem p)
    exact ⟨a+b,by rw [map_add,ta,tb,add_zero],by rw [map_add,da,db],ma.add mb⟩

lemma Twice.scale (k : Twice f) (r : ℝ) : Twice (pc r*f) := by
  obtain ⟨b,l,h⟩ := k
  refine ⟨_,(qC r).pack.mul l,?_⟩
  simp only [Derivation.leibniz,smul_eq_mul,h,PowerSeries.derivative_C,mul_zero,add_zero]

lemma Twice.sum {ι : Type} (s : Finset ι) {u : ι → ps}
    (k : ∀ i∈s, Twice (u i)) : Twice (∑ i∈s,u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,.nil,by rw [map_zero,map_zero,Finset.sum_empty]⟩
  | @insert i s h ih =>
    obtain ⟨a,l,r⟩ := k i (Finset.mem_insert_self _ _)
    obtain ⟨b,t,d⟩ := ih fun j p => k j (Finset.mem_insert_of_mem p)
    exact ⟨_,l.add t,by rw [map_add,map_add,r,d,Finset.sum_insert h]⟩

lemma Twice.result (k : Twice f) (x : δ (δ g)=f) : Stack g := by
  obtain ⟨b,l,h⟩ := k
  have η (w : ps) (d : δ w=0) : w=pc (PowerSeries.constantCoeff w) :=
    PowerSeries.derivative.ext (by rw [d,PowerSeries.derivative_C])
      (by rw [PowerSeries.constantCoeff_C])
  have p := η (δ g-δ b) (by rw [map_sub,x,h,sub_self])
  let r := PowerSeries.constantCoeff (δ g-δ b)
  have q := η (g-b-pc r*px) (by
    rw [map_sub,map_sub,p,PowerSeries.derivative_C_mul_X,sub_self])
  have r' := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp q)
  rw [r']
  exact ((qC _).pack.add ((qC r).mul qX).pack).add l

end Foam
