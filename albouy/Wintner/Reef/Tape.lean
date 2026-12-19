module

public import Reef.Path

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

def Dom (R : Graph) (f : ps) := ∃ g, R f g

structure Tests (R : Graph) (I : ps → Prop) : Prop where
  add : ∀ {x y}, I x → I y → I (x+y)
  mul : ∀ {x y}, Dom R x → I y → I (x*y)
  der : ∀ {x}, I x → I (δ x)

def Pure (R : Graph) : Prop :=
  ∀ {I}, Tests R I → ∀ {f}, Dom R f → f≠0 → I f → I 1

structure Tape (b : ℂ) (R : Graph) : Prop where
  lit : ∀ r, R (pc r) (real r)
  ind : R px (point b)
  add : ∀ {f g a c}, R f a → R g c → R (f+g) (a+c)
  neg : ∀ {f a}, R f a → R (-f) (-a)
  mul : ∀ {f g a c}, R f a → R g c → R (f*g) (a*c)
  feed : ∀ {f a}, R f a → ∃ h, R (δ f) h ∧ Along a h
  sound : ∀ {a}, R 0 a → Same a 0
  simple : Pure R

variable {R S : Graph} {f g : ps} {a c : TT} {b : ℂ} (u : Tape b R)
lemma Dom.mono (i : R ≤ S) (h : Dom R f) : Dom S f :=
  h.imp fun _ e => i _ _ e

lemma Tests.mono {I} (i : R ≤ S) (h : Tests S I) : Tests R I :=
  ⟨h.add,fun z => h.mul (z.mono i),h.der⟩

namespace Tape
include u

lemma zero : R 0 0 := by
  simpa only [show real 0=0 by ext; simp [real],map_zero] using u.lit 0

lemma one : R 1 1 := by
  simpa only [show real 1=1 by ext; simp [real],map_one] using u.lit 1

lemma sub (h : R f a) (j : R g c) : R (f-g) (a-c) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]
  exact u.add h (u.neg j)

lemma pow (h : R f a) (n : ℕ) : R (f^n) (a^n) := by
  induction n with
  | zero => simp only [pow_zero];exact u.one
  | succ n ih => rw [pow_succ,pow_succ];exact u.mul ih h

lemma unique (h : R f a) (j : R f c) : Same a c := by
  have z := u.sub h j
  rw [sub_self] at z
  intro x
  filter_upwards [u.sound z x] with t e
  exact sub_eq_zero.mp e

lemma nil : Dom R 0 := ⟨0,u.zero⟩
lemma unit : Dom R 1 := ⟨1,u.one⟩
lemma scalar (r : ℝ) : Dom R (pc r) := ⟨_,u.lit r⟩
lemma var : Dom R px := ⟨_,u.ind⟩

lemma plus (h : Dom R f) (j : Dom R g) : Dom R (f+g) := by
  obtain ⟨_,v⟩ := h
  obtain ⟨_,w⟩ := j
  exact ⟨_,u.add v w⟩

lemma minus (h : Dom R f) (j : Dom R g) : Dom R (f-g) := by
  obtain ⟨_,v⟩ := h
  obtain ⟨_,w⟩ := j
  exact ⟨_,u.sub v w⟩

lemma opp (h : Dom R f) : Dom R (-f) := by
  obtain ⟨_,v⟩ := h
  exact ⟨_,u.neg v⟩

lemma times (h : Dom R f) (j : Dom R g) : Dom R (f*g) := by
  obtain ⟨_,v⟩ := h
  obtain ⟨_,w⟩ := j
  exact ⟨_,u.mul v w⟩

lemma prime (h : Dom R f) : Dom R (δ f) := by
  obtain ⟨_,v⟩ := h
  exact (u.feed v).imp fun _ e => e.1

/-- Cancellation in a differential ring when all denominators form a differential ideal. -/
lemma clear {h j : ps} (dh : Dom R h) (dj : Dom R j) (step : δ g=h*g+j)
    (x : Dom R f) (n : f ≠ 0) (y : Dom R (f*g)) : Dom R g := by
  let I : ps→Prop := fun k => Dom R k ∧ Dom R (k*g)
  have t : Tests R I := by
    constructor
    · rintro a c ⟨i,k⟩ ⟨l,r⟩
      exact ⟨u.plus i l,by rw [add_mul]; exact u.plus k r⟩
    · rintro a c i ⟨l,r⟩
      exact ⟨u.times i l,by rw [mul_assoc]; exact u.times i r⟩
    · rintro a ⟨i,k⟩
      refine ⟨u.prime i,?_⟩
      have e : δ a * g = δ (a*g) - (h*(a*g)+a*j) := by
        rw [Derivation.leibniz,step,smul_eq_mul,smul_eq_mul]
        ring
      rw [e]
      exact u.minus (u.prime k) (u.plus (u.times dh k) (u.times i dj))
  simpa only [one_mul] using (u.simple t x n ⟨x,y⟩).2

lemma primitive {h : ps} (dg : Dom R (δ g)) (x : Dom R h) (n : h ≠ 0)
    (y : Dom R (h*g)) : Dom R g :=
  u.clear u.nil dg (by rw [zero_mul,zero_add]) x n y

end Tape

end Reef
