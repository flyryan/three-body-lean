module

public import Tide.Ray

@[expose] public section
noncomputable section
namespace Tide
open Set Filter Topology Polynomial
open Foam Horizon Reef
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "bk" => PowerSeries (PowerSeries ℝ)
local notation "bc" => (PowerSeries.C (R:=ps))
local notation "bx" => (PowerSeries.X (R:=ps))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
local notation "atₑ" => (PowerSeries.coeff (R:=ps))

local notation "cz" => PowerSeries ℂ
local notation "zc" => (PowerSeries.C (R:=ℂ))
local notation "zx" => (PowerSeries.X (R:=ℂ))
local notation "atₓ" => (PowerSeries.coeff (R:=ℂ))
variable {b A B : ℂ} {p q : ℤ} {c : ℝ} {z f g : ps} {R : Graph}
def Scaled (R : Graph) (c : ℝ) (p : ℤ) (f : ps) (A : ℂ) := ∃ a, R f a ∧ Leading p (a c) A

namespace Scaled

lemma dom (u : Scaled R c p f A) : Dom R f := u.imp fun _ k=>k.1
lemma bump (u : Scaled R c p f A) (v : p<q) : Scaled R c q f 0 := by
  obtain ⟨a,i,h⟩ := u
  exact ⟨a,i,h.bump v⟩

variable (d : Route b z R)
include d

lemma seen (u : Scaled R c p f A) {a} (k : R f a) : Leading p (a c) A := by
  obtain ⟨_,i,h⟩ := u
  exact h.of_eq (d.unique i k c)

lemma unique (u : Scaled R c p f A) (v : Scaled R c p f B) : A=B := by
  obtain ⟨a,i,h⟩ := u
  exact h.unique (v.seen d i)

lemma mul (u : Scaled R c p f A) (v : Scaled R c q g B) : Scaled R c (p+q) (f*g) (A*B) := by
  obtain ⟨a,i,h⟩ := u
  obtain ⟨a',i',h'⟩ := v
  exact ⟨_,d.mul i i',h.mul h'⟩

lemma add (u : Scaled R c p f A) (v : Scaled R c p g B) : Scaled R c p (f+g) (A+B) := by
  obtain ⟨a,i,h⟩ := u
  obtain ⟨a',i',h'⟩ := v
  exact ⟨_,d.add i i',h.add h'⟩

lemma sub (u : Scaled R c p f A) (v : Scaled R c p g B) : Scaled R c p (f-g) (A-B) := by
  obtain ⟨a,i,h⟩ := u
  obtain ⟨a',i',h'⟩ := v
  exact ⟨_,d.sub i i',h.sub h'⟩

lemma lower (u : Scaled R c p f A) (e : A≠0) (v : Scaled R c (p+q) (f*g) (A*B))
    (w : Dom R g) : Scaled R c q g B := by
  obtain ⟨a,i,h⟩ := u
  obtain ⟨a',i'⟩ := w
  exact ⟨_,i',h.lower e (v.seen d (d.mul i i'))⟩

lemma zero : Scaled R c p 0 0 := by
  refine ⟨_,d.zero,?_⟩
  simp only [Leading,show Ray p ((0:TT) c)=fun _=>0 by ext;simp [Ray]]
  exact tendsto_const_nhds

lemma lit (x : ℝ) : Scaled R c 0 (pc x) (↑x) := by
  refine ⟨_,d.lit x,?_⟩
  rw [Leading,ray_zero]
  exact tendsto_const_nhds

lemma ind : Scaled R c 0 px b := by
  refine ⟨_,d.ind,?_⟩
  rw [Leading,ray_zero]
  have t : Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  change Tendsto (fun x : ℝ=>b+(x:ℂ)^2) (𝓝[>] 0) (𝓝 b)
  simpa using (tendsto_const_nhds (x:=b)).add (t.ofReal.pow 2)

lemma one : Scaled R c 0 1 1 := by
  simpa using (lit (c:=c) d 1)

lemma sum {ι} {s : Finset ι} {x : ι → ps} {y : ι → ℂ}
    (w : ∀ i∈s, Scaled R c p (x i) (y i)) : Scaled R c p (∑ i∈s,x i) (∑ i∈s,y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero d
  | @insert a s h k =>
    rw [Finset.sum_insert h,Finset.sum_insert h]
    exact add d (w a (Finset.mem_insert_self _ _)) (k fun _=>w _ ∘ Finset.mem_insert_of_mem)

end Scaled

end Tide
