module

public import ThreeBody.SpaceNewtonTwelve

/-! # What qualifies as a close approach under the physical clock -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

inductive Pair
  | ab
  | bc
  | ac
  deriving DecidableEq, Repr, Inhabited

def pick {α : Type} (i : Pair) (p : Bodies α) : α :=
  match i with
  | .ab => p.1
  | .bc => p.2.1
  | .ac => p.2.2

noncomputable def edge (i : Pair) (Q : Triple3) : E := pick i (gaps Q)
noncomputable def distance (F : ℝ → Triple3) (i : Pair) (t : ℝ) := ‖edge i (F t)‖

/-- A local minimum of one specified distance, strictly below 0.6.
No assumption about a prior minimum or an exit and reentry is made. -/
def Visit (F : ℝ → Triple3) (i : Pair) (t : ℝ) : Prop :=
  distance F i t < 3/5 ∧ IsLocalMin (distance F i) t

def Encounter (F : ℝ → Triple3) (i : Pair) (t : ℝ) : Prop :=
  t ∈ Ioo (0:ℝ) 12 ∧ Visit F i t

lemma edge_sub (i : Pair) (P Q : Triple3) : edge i (P-Q) = edge i P - edge i Q := by
  cases i <;> exact sub_sub_sub_comm _ _ _ _

lemma edge_smul (i : Pair) (c : ℝ) (P : Triple3) : edge i (c • P) = c • edge i P := by
  cases i <;> exact (smul_sub _ _ _).symm

lemma pick_le (i : Pair) (h : ‖P‖ ≤ x) : ‖pick i P‖ ≤ x := by
  obtain ⟨a,b,c⟩ := split_bound h
  cases i
  · exact a
  · exact b
  exact c

lemma edge_error (i : Pair) (hp : ‖P-Q‖ ≤ ρ) :
    ‖edge i P - edge i Q‖ ≤ 2*ρ := by
  have h := pick_le i (gaps_close hp)
  cases i <;> exact h

lemma edge_deriv (i : Pair) (hp : HasDerivAt F P t) :
    HasDerivAt (fun u => edge i (F u)) (edge i P) t := by
  have ha : HasDerivAt (fun u => (F u).1) P.1 t := hp.fst
  have hb : HasDerivAt (fun u => (F u).2.1) P.2.1 t := hp.snd.fst
  have hc : HasDerivAt (fun u => (F u).2.2) P.2.2 t := hp.snd.snd
  cases i
  · exact hb.sub ha
  · exact hc.sub hb
  exact hc.sub ha

noncomputable def approach (F : ℝ → Triple3) (i : Pair) (t h x : ℝ) :=
  edge i (F (t+h*x))

lemma shift_min {f : ℝ → ℝ} (ht : h ≠ 0) :
    IsLocalMin (fun y => f (t+h*y)) x ↔ IsLocalMin f (t+h*x) := by
  constructor
  · intro a
    have b : ∀ᶠ z in 𝓝 x, f (t+h*x) ≤ f (t+h*z) := a
    have c : Tendsto (fun z => (z-t)/h) (𝓝 (t+h*x)) (𝓝 x) := by
      have hv : Continuous (fun z : ℝ => (z-t)/h) := by fun_prop
      simpa only [add_sub_cancel_left,mul_div_cancel_left₀ _ ht] using
        (hv.tendsto (t+h*x))
    change ∀ᶠ z in 𝓝 (t+h*x), f (t+h*x) ≤ f z
    filter_upwards [c.eventually b] with z hz
    simpa only [mul_div_cancel₀ _ ht,add_sub_cancel] using hz
  intro a
  exact a.comp_continuous (g := fun y : ℝ => t+h*y) (by fun_prop)

end Newton

end ThreeBody.Space
