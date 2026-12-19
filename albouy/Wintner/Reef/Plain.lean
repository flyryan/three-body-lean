module

public import Reef.Sheet
public import Reef.Max

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

variable {R : Graph} {b : ℂ} {f g : ps} {a c : TT}

/-- No dependence on the primitive-shift parameter. -/
def Static (a : TT) : Prop := ∀ r, a r =ᶠ[𝓝[>] (0:ℝ)] a 0

lemma Static.mul (h : Static a) (j : Static c) : Static (a*c) :=
  fun r => (h r).mul (j r)

lemma Static.add (h : Static a) (j : Static c) : Static (a+c) :=
  fun r => (h r).add (j r)

lemma Static.cancel (u : Static a) (k : Nonzero a) (e : Static (a*c)) : Static c := by
  intro r
  filter_upwards [u r,k r,e r] with t j p q
  simp only [Pi.mul_apply] at q
  rw [←j] at q
  exact mul_left_cancel₀ p q

lemma Static.swap (u : Static a) (e : Same a c) : Static c :=
  fun r => ((e r).symm.trans (u r)).trans (e 0)

def Plain (f : ps) (a : TT) := Stack f ∧ Static a

lemma Sat.static (k : ∀ f a, R f a → Static a) (e : Sat R f a) :
    Static a := by
  obtain ⟨_,_,_,p,l,r,j⟩ := e
  exact (k _ _ p).cancel l ((k _ _ r).swap j.symm)

lemma Sat.plain (b : ℂ) : Sat (Origin b) ≤ Plain := by
  intro f a h
  refine ⟨?_,Sat.static ?_ h⟩
  · obtain ⟨_,_,_,⟨p,rfl,rfl⟩,w,⟨q,h,_⟩,_⟩ := h
    have z : p≠0 := by
      intro e
      subst p
      have k := (w 0).exists
      rw [map_zero] at k
      exact k.elim fun _ j => j rfl
    exact QuotientGerm.pack ⟨p,q,z,h⟩
  · rintro f a ⟨p,rfl,rfl⟩ r
    filter_upwards with u
    rw [paint_val,paint_val]

lemma rational (b : ℂ) (h : QuotientGerm f) : Dom (Sat (Origin b)) f := by
  obtain ⟨p,q,l,e⟩ := h
  refine ⟨paint b q/paint b p,p,paint b p,paint b q,⟨p,rfl,rfl⟩,
    paint_nonzero b l,⟨q,e,rfl⟩,?_⟩
  intro c
  filter_upwards [paint_nonzero b l c] with t j
  exact mul_div_cancel₀ _ j

lemma radical (b : ℂ) (h : Atom f) (n : f≠0) :
    ∃ y : TT, Static y ∧ Nonzero y ∧ Sat (Origin b) (f*f) (y*y) ∧
      ∀ c, ∀ᶠ u in 𝓝[>] (0:ℝ), DifferentiableAt ℝ (y c) u := by
  obtain ⟨p,q,l,e⟩ := h.self
  have qn : q≠0 := by
    intro j
    rw [j,coe_zero] at e
    exact mul_ne_zero (poly_ne l) (mul_ne_zero n n) e
  obtain ⟨y,r,s⟩ := paint_root b qn
  obtain ⟨w,i,d⟩ := paint_root b l
  have k : ∀ᶠ u in 𝓝[>] (0:ℝ), w u≠0 := by
    filter_upwards [paint_nonzero b l 0] with u j
    rw [i] at j
    exact fun a => j (by rw [a];ring)
  refine ⟨fun _ => y/w,fun _ => .rfl,?_,
    ⟨p,paint b p,paint b q,⟨p,rfl,rfl⟩,paint_nonzero b l,⟨q,e,rfl⟩,?_⟩,?_⟩
  · intro c
    filter_upwards [k,paint_nonzero b qn c] with u j a
    rw [r] at a
    exact div_ne_zero (fun z => a (by rw [z];ring)) j
  · intro c
    filter_upwards [k] with u j
    simp only [Pi.mul_apply,Pi.div_apply,i,r]
    field_simp
  · intro c
    filter_upwards [s,d,k] with u a z m
    exact a.div z m

end Reef
