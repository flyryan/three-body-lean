module

public import EqualStep.Origin
public import Horizon.Separate

@[expose] public section
noncomputable section
namespace EqualStep
open Set Filter Topology Polynomial Horizon
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {f g h q v : ℝ → ℝ} {u w a c d b : ℝ} {n i k : ℕ} {s p r : ps}
variable {ν t : ℝ}

structure Tracked (n : ℕ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  regular : Regular n f
  lim : Tendsto f atTop (𝓝 a)

lemma track_const (n : ℕ) (u : ℝ) : Tracked n (fun _ => u) u :=
  ⟨regular_const _ _,tendsto_const_nhds⟩

lemma Tracked.sub (q : Tracked n f a) (s : Tracked n g b) :
    Tracked n (fun x => f x-g x) (a-b) := ⟨q.regular.sub s.regular,q.lim.sub s.lim⟩
lemma Tracked.mul (q : Tracked n f a) (s : Tracked n g b) :
    Tracked n (fun x => f x*g x) (a*b) := ⟨q.regular.mul s.regular,q.lim.mul s.lim⟩
lemma Tracked.pow (q : Tracked n f a) (k : ℕ) :
    Tracked n (fun x => f x^k) (a^k) := ⟨q.regular.pow _,q.lim.pow _⟩
lemma Tracked.inv (q : Tracked n f a) (d : a ≠ 0) :
    Tracked n (fun x => (f x)⁻¹) (a⁻¹) := ⟨q.regular.inverse q.lim d,q.lim.inv₀ d⟩
lemma Tracked.root (q : Tracked n f a) (d : 0<a) :
    Tracked n (fun x => √(f x)) (√a) := ⟨q.regular.root q.lim d,q.lim.sqrt⟩
lemma track_sum {ι : Type} (s : Finset ι) {u : ι → ℝ → ℝ} {v : ι → ℝ}
    (h : ∀ i∈s, Tracked n (u i) (v i)) : Tracked n (fun t => ∑ i∈s, u i t) (∑ i∈s, v i) :=
  ⟨Regular.sum _ fun i hi => (h i hi).regular,
    tendsto_finsetSum _ fun i hi => (h i hi).lim⟩

open Tilt Four
variable {ι : Type} [Fintype ι] {q : ℝ → Row ι ℝ} {u : Row ι ℝ}
lemma track_dot {X Y : ℝ → V ℝ} {x y : V ℝ} {n : ℕ}
    (h : ∀ i, Tracked n (fun t => X t i) (x i))
    (k : ∀ i, Tracked n (fun t => Y t i) (y i)) :
    Tracked n (fun t => X t ⬝ᵥ Y t) (x ⬝ᵥ y) :=
  track_sum _ (u:=fun i t => X t i*Y t i) (v:=fun i => x i*y i) (fun i _ => (h i).mul (k i))

lemma track_len {X : ℝ → V ℝ} {x : V ℝ} {n : ℕ}
    (h : ∀ i, Tracked n (fun t => X t i) (x i)) (hx : x≠0) :
    Tracked n (fun t => len (X t)) (len x) := by
  simp only [len,root_real]
  exact (track_dot h h).root (dot_pos hx)

omit [Fintype ι] in
lemma track_term {n : ℕ} (m : ι → ℝ)
    (h : ∀ i k, Tracked n (fun t => q t i k) (u i k)) (p : Four.Apart u) (i j : ι) :
    Tracked n (fun t => m j*(len (q t j - q t i))⁻¹ ^ 3) (m j*(len (u j-u i))⁻¹ ^ 3) := by
  by_cases e : j=i
  · subst j
    simpa only [sub_self] using track_const n (m i*(len (0 : V ℝ))⁻¹ ^3)
  have w := sub_ne_zero.mpr (p j i e)
  have y := track_len (X:=fun t => q t j-q t i) (fun r => (h j r).sub (h i r)) w
  exact (track_const n _).mul ((y.inv (len_pos w).ne').pow _)

lemma track_force {n : ℕ} (m : ι → ℝ)
    (h : ∀ i k, Tracked n (fun t => q t i k) (u i k)) (p : Four.Apart u) (i : ι) (k : Idx) :
    Tracked n (fun t => force m (q t) i k) (force m u i k) := by
  simp only [force,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  exact track_sum _ (u:=fun j t => m j*(len (q t j-q t i))⁻¹^3 * (q t j k-q t i k))
    (v:=fun j => m j*(len (u j-u i))⁻¹^3*(u j k-u i k))
    (fun j _ => (track_term m h p i j).mul ((h j k).sub (h i k)))

end EqualStep
