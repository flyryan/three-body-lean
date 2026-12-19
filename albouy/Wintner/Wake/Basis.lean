module

public import Wake.Cross

@[expose] public section
noncomputable section
namespace Wake
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding grav pivot_dot lever_dot angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
open Sail
local notation "dp" => DualNumber ps
open TrivSqZeroExt
variable {g : Profile} {n : V ℝ}
open Shadow
open Ridge
variable {L : Grid ι} {k a : ℝ} {h : Profile} {W : Row ι ℝ} {Z : ι→ℝ}


namespace Deck
variable (p : Deck m u b L x y z k a)
include p

lemma uniform' (e : ι) : ∀ i,u i ⬝ᵥ z=u e ⬝ᵥ z := by
  intro i
  exact sub_eq_zero.mp ((sub_dotProduct _ _ _).symm.trans (p.flat i e))

lemma classify (i j : ι) : tag m u i j=
    signature a 0 0 k (angle u x j-angle u x i) (angle u y j-angle u y i) := by
  obtain ⟨r,s,q⟩ := p.norms i j
  rw [tag,profile,r,s,q,signature,zero_mul,zero_mul,add_zero,zero_add]

lemma rest {g : Profile} (w : ¬mixed g) (f : resolves m u L x) (h : resolves m u L y)
    (j : Comb (angle u x) (angle u y) Z r s) : L.Holds (rows m u g Z) := by
  have h₁ := other (p.hX.both p.hY p.first) f
  have h₂ := other (p.hX.both p.hY p.rate) h
  obtain ⟨_,_,_,v,π⟩ := p.radial
  obtain ⟨α,β,k⟩ := interpolate v (mask_along a 0 0 k r s g)
  apply h₁.both h₂ (p:=α) (r:=β)
  have e (i : ι) : rows m u g Z i =
      α*actOn m u (straightBin m u) (angle u x) i+
      β*actOn m u (straightBin m u) (angle u y) i := by
    simp only [rows,actOn,sliceSum,mul_sum,←sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    by_cases f : straightBin m u i l
    · have u₁ := k _ _ (π i l f)
      rw [mask,←p.classify] at u₁
      simp only [ite_eq_left f,oneBin,interaction,j l i]
      split
      next d => rw [ite_eq_left d] at u₁;linear_combination m l*(len (u l-u i))⁻¹^3*u₁
      next d => rw [ite_eq_right d] at u₁;linear_combination m l*(len (u l-u i))⁻¹^3*u₁
    have n : ¬oneBin m u g i l := fun eq=>f (show ¬mixed (tag m u i l) by rw [show tag m u i l=g from eq];exact w)
    rw [ite_eq_right n,ite_eq_right f,ite_eq_right f]
    ring
  intro i l
  rw [e,e]
  ring

lemma entire (f : resolves m u L x) (g : resolves m u L y)
    (w : L.Holds Z) : ∀ k∈bins m u,L.Holds (rows m u k Z) := by
  obtain ⟨r,s,p'⟩ := p.hX.join p.hY w p.base
  intro k v
  by_cases n : mixed k
  · apply (f k v n).both (g k v n) (p:=r) (r:=s)
    intro i j
    simp only [rows,actOn_linear p']
    ring
  exact p.rest n f g p'

lemma vanish_err (f : resolves m u L x) (g : resolves m u L y) (h : L.Holds Z) (i : ι) :
    err L (sheet (predicted m u) (col Z)) i=0 :=
  err_sheet (p.entire f g h) (fun k=>invr k^3) i

lemma leading (f : resolves m u L x) (g : resolves m u L y)
    (v : V ℝ) (h : L.Holds (angle u v)) (k : L.Holds (angle (force m u) v)) (i : ι) :
    err L (sheet (predicted m u) (shifted m u v)) i=0 := by
  have a := p.vanish_err f g h i
  have b := p.vanish_err f g k i
  rw [shifted,sub_eq_add_neg,←neg_smul,←one_smul ps (col (angle u v)),sheet_sum]
  simp only [err,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul] at *
  linear_combination a-px*b

lemma side_bound (s : Separate m I q v u) (l : Gives m q u b)
    (f : resolves m u L x) (g : resolves m u L y) (i : ι)
    (w : V ℝ) (h : L.Holds (angle u w)) (k : L.Holds (angle (force m u) w)) :
    Head (fun t=>L.err (angle (q t) w) i) (pc (L.err (angle b w) i)) := by
  have j := err_head L (f:=fun t=>t^2 • angle (force m (q t)) w) (force_head s w) i
  rw [p.leading f g w h k] at j
  apply (stop s l p.fit (p.closed f g p.fit) i w).lead
  intro n
  refine (j.unshift n).congr ?_
  filter_upwards with t
  rw [err_scale]
  ring

lemma cross_bound (s : Separate m I q v u) (l : Gives m q u b)
    (f : resolves m u L x) (g : resolves m u L y) (o : aligned u b y z) (i : ι) :
    Head (fun t=>t*L.err (angle (q t) z) i) 0 := by
  have a : L.Holds (angle b z) :=
    p.hY.both p.hY (p:=1) (r:=0) (fun i j=>by rw [o i j,one_mul,zero_mul,add_zero])
  have h := err_head L (f:=fun t=>t^3 • angle (force m (q t)) z)
    (normal_force s l (p.uniform' L.o)) i
  rw [p.vanish_err f g a] at h
  simp only [err_scale] at h
  have n := stop s l p.fit (p.closed f g p.fit) i z
  have z₀ := n.start
  rw [a i] at z₀
  refine (h.raise_zero (r:=2) (by decide) n.vel n.stop).raise_one ?_ z₀
  filter_upwards [n.pos,eventually_gt_atTop 0] with t d j
  have w (u : ℝ) : t^2*u/t/t=u := by field_simp
  rw [w]
  exact d


end Deck

end Wake
