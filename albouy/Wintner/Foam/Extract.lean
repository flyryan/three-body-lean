module

public import Foam.Multiply

@[expose] public section
noncomputable section
namespace Foam
open Set Filter Topology Polynomial

local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
open Horizon
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {z : ps} {a b : dp} {f g : ℝ → ℝ} {s t u v : ps}

/-- Extract one chosen radical class as an infinitesimal variation. -/
structure Lifted (z : ps) (f : ℝ → ℝ) (a : dp) : Prop where
  passive : Stack a.fst
  second : ∃ t, Layer f a.fst t ∧ Echo z t a.snd

namespace Lifted
lemma head (l : Lifted z f a) : Head f a.fst := by
  obtain ⟨_,h,_⟩ := l.second
  exact h.top

lemma congr (l : Lifted z f a) (h : f =ᶠ[atTop] g) : Lifted z g a := by
  obtain ⟨t,u,w⟩ := l.second
  exact ⟨l.passive,t,u.congr h,w⟩

lemma add (l : Lifted z f a) (h : Lifted z g b) : Lifted z (fun x => f x+g x) (a+b) := by
  obtain ⟨t,u,w⟩ := l.second
  obtain ⟨v,p,q⟩ := h.second
  exact ⟨l.passive.add h.passive,_,u.add p,w.add q⟩

lemma sub (l : Lifted z f a) (h : Lifted z g b) : Lifted z (fun x => f x-g x) (a-b) := by
  obtain ⟨t,u,w⟩ := l.second
  obtain ⟨v,p,q⟩ := h.second
  exact ⟨l.passive.sub h.passive,_,u.sub p,w.sub q⟩

lemma mul (l : Lifted z f a) (h : Lifted z g b) : Lifted z (fun x => f x*g x) (a*b) := by
  obtain ⟨t,u,w⟩ := l.second
  obtain ⟨v,p,q⟩ := h.second
  refine ⟨l.passive.mul h.passive,_,u.mul p,?_⟩
  rw [DualNumber.snd_mul]
  exact (q.scale l.passive).add (w.times h.passive)

lemma fixed (z : ps) (c : ℝ) : Lifted z (fun _ => c) (dual (pc c) 0) :=
  ⟨(qC c).pack,_,Layer.fixed _,Echo.passive _ Stack.nil⟩

lemma nat (z : ps) (n : ℕ) : Lifted z (fun _ => (n:ℝ)) (n:dp) := by
  have eq : dual (pc (n:ℝ)) 0=(n:dp) := by
    apply TrivSqZeroExt.ext <;> simp [dual]
  rw [←eq];exact fixed z _

lemma sum {ι : Type*} (l : Finset ι) {f : ℝ→ι→ℝ} {s : ι→dp}
    (x : ∀ i∈l,Lifted z (fun t => f t i) (s i)) :
    Lifted z (fun t => ∑ i∈l,f t i) (∑ i∈l,s i) := by
  classical
  induction l using Finset.induction_on with
  | empty => simpa using nat z 0
  | @insert i l k ih =>
    simp only [Finset.sum_insert k]
    exact (x i (Finset.mem_insert_self _ _)).add (ih fun j v => x j (Finset.mem_insert_of_mem v))

lemma shift (z : ps) (k : Head f s) (m : Stack s) :
    Lifted z (fun x => f x/x) 0 := ⟨.nil,s,Layer.shift k,Echo.passive _ m⟩

lemma zero (x : Lifted z f a) (d : Atom z) (n : z≠0) (l : ∀ᶠ x in atTop,f x=0) : a=0 := by
  refine TrivSqZeroExt.ext (x.head.zero l) ?_
  obtain ⟨t,k,w⟩ := x.second
  rw [(k.congr (g:=fun _ => 0) l).unique (Layer.fixed 0)] at w
  exact w.zero d n

end Lifted

end Foam
