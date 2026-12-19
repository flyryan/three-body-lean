module

public import Foam.Lift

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

/-- Linear coefficient of one class in a sum of regular radicals. -/
def Count (z f : ps) (c : ℝ) := ∃ g, Mark z f g ∧ PowerSeries.coeff 1 g=c

variable {z : ps} {c d : ℝ}

lemma Count.zero (z : ps) : Count z 0 0 := ⟨_,Mark.zero _,by rw [map_zero]⟩

lemma Count.add (k : Count z f c) (e : Count z g d) : Count z (f+g) (c+d) := by
  obtain ⟨v,b,s⟩ := k
  obtain ⟨w,t,r⟩ := e
  exact ⟨_,b.add t,by rw [_root_.map_add,s,r]⟩

lemma Count.sub (k : Count z f c) (e : Count z g d) : Count z (f-g) (c-d) := by
  obtain ⟨v,b,s⟩ := k
  obtain ⟨w,t,r⟩ := e
  exact ⟨_,b.sub t,by rw [_root_.map_sub,s,r]⟩

lemma Count.scale (k : Count z f c) (r : ℝ) : Count z (pc r*f) (r*c) := by
  obtain ⟨v,b,s⟩ := k
  exact ⟨_,b.scale (qC _),by rw [PowerSeries.coeff_C_mul,s]⟩

lemma Count.sum {ι : Type} (s : Finset ι) {u : ι → ps} {v : ι → ℝ}
    (k : ∀ i∈s, Count z (u i) (v i)) : Count z (∑ i∈s,u i) (∑ i∈s,v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero _
  | @insert i s h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact (k i (Finset.mem_insert_self _ _)).add (ih fun j q => k j (Finset.mem_insert_of_mem q))

lemma Count.stack (k : Count z f c) (d : Atom z) (n : z≠0) : Stack f := by
  obtain ⟨g,a,_⟩ := k
  exact a.stack d n

lemma Badge.silent (h : Badge i) (x : QuotientGerm f) : Count (denom i) f 0 :=
  ⟨_,h.omitQ x,by rw [_root_.map_zero]⟩

lemma Badge.piece_count (h : Badge i) (v : BranchOK j) (a b : ℝ) :
    Count (denom i) (piece j a b) (if j=i then b-j.1*a else 0) := by
  have m := ((h.read v).scale (line_q a b)).sub (h.omitQ (qC a))
  rw [sub_zero] at m
  refine ⟨_,m,?_⟩
  split
  · have k := congrArg PowerSeries.constantCoeff (lift_d v a b)
    rw [←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_derivative] at k
    simpa [line,PowerSeries.coeff_zero_eq_constantCoeff,reciprocal_one v] using k
  rw [mul_zero,_root_.map_zero]

lemma Badge.lift_integral (h : Badge i) (v : BranchOK j) (c d : ℝ)
    (x : j.2=j.1^2 → d=j.1*c) :
    ∃ w, PowerSeries.constantCoeff w=0 ∧ δ w=line c d*invr j^3 ∧
      Count (denom i) w (if j=i then c else 0) := by
  obtain ⟨a,b,t,r⟩ := lift_coeff j c d x
  exact ⟨piece j a b,piece_start v,by rw [piece_d v,t,r],by rw [←t];exact h.piece_count v a b⟩

end Foam
