module

public import Wake.Basis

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

lemma intercept (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (o : aligned u b y z)
    (f : resolves m u L x) (g : resolves m u L y) (i : ι) :
    L.err (angle b y) i=0 := by
  have X := p.side_bound s l f g i x p.hX (p.hX.both p.hY p.first)
  have Y := p.side_bound s l f g i y p.hY (p.hX.both p.hY p.rate)
  have Z := p.cross_bound s l f g o i
  have A w := first_column s w
  have B := measure (f:=fun t=>angle (atScale q t) y)
    (g:=fun t i=>height q z (u L.o ⬝ᵥ z) i t) (B:=col (angle b z))
    L (A y) (s.normal_head l (p.uniform' L.o))
  have C := measure (f:=fun t=>angle (atScale q t) x)
    (g:=fun t i=>height q z (u L.o ⬝ᵥ z) i t) (B:=col (angle b z))
    L (A x) (s.normal_head l (p.uniform' L.o))
  have D := measure (f:=fun t=>angle (atScale q t) x)
    (g:=fun t=>angle (atScale q t) y) L (A x) (A y)
  have H := (((X.mul B).sub (Y.mul C)).add (Z.mul D)).zero (by
    filter_upwards [e,eventually_gt_atTop 0] with t k ht
    exact identity k L x y z i ht _)
  rw [zero_mul,add_zero,floor o p.first,side o p.rate] at H
  simp only [map_zero,mul_zero,zero_mul,zero_sub,neg_eq_zero] at H
  have a := congrArg PowerSeries.constantCoeff H
  simpa [sub_eq_zero, p.base, mul_eq_zero] using a


lemma companion (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t))
    (r : resolves m u L x) :
    ∃ T q' v', Shadow.Duo m (Ioi T) q v q' v' u b (L.project b) := by
  obtain ⟨T,q',v',w,h⟩ := Outbound.prescribe p.mass p.disjoint (L.project b)
  obtain ⟨D,d⟩ := eventually_atTop.mp (s.late.and w.late)
  refine ⟨D,q',v',Oar.tail s (fun _ t=>(d _ (le_of_lt t)).1),Oar.tail w (fun _ t=>(d _ (le_of_lt t)).2),
    l,h,e,?_⟩
  exact (Oar.cell w h p.fit (fun _ d=>p.closed r (p.vertical s l e) d) (L.closed _)).mono
    fun t z=>stage ((L.fixed _).mp z)

lemma column (i : ι) : L.res b i ⬝ᵥ z=0 := by
  rw [L.drop]
  exact (p.hY.both p.hY (Z:=angle b z) (p:=1) (r:=0)
    (fun i j=>by rw [p.tilt i j,one_mul,zero_mul,add_zero])) i

lemma diffNormal (i : ι) : L.project b i ⬝ᵥ z=b i ⬝ᵥ z := by
  apply Eq.symm
  rw [←sub_eq_zero,←sub_dotProduct]
  exact p.column i

lemma diffY (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t))
    (r : resolves m u L x) (i : ι) : angle (L.res b) y i=0 := by
  rw [angle,L.drop]
  exact p.intercept s l e p.tilt r (p.vertical s l e) i

lemma resolved (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t))
    (r : resolves m u L x) (i : ι) : L.res b i=angle (L.res b) x i • x := by
  have g := p.axes (L.res b i) (p.column i)
  have j : L.res b i ⬝ᵥ y=0 := p.diffY s l e r i
  rwa [j,zero_smul,zero_add] at g


end Deck

end Wake
