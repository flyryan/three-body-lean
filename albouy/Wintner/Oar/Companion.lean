module

public import Oar.Offset

@[expose] public section
noncomputable section
namespace Oar
open Set Filter Topology Polynomial

open Four
open Tilt hiding pairs
open Horizon hiding angle interaction predicted inferred chart pairs Duo bias pivot lever surge surgeRate
open scoped Matrix
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
variable {ι : Type} [Fintype ι] {m : ι → ℝ} {u b : Row ι ℝ} {x y z : V ℝ}
  {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
open Beam Finset
open scoped Classical
variable {X Y : ι → ℝ} {r s : ℝ} {i j : ι}
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a a₁ b₁ c d : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {l j' i' o : ι}


lemma tail (s : Separate m I q v u) {T : ℝ} (h : Ioi T ⊆ I) :
    Separate m (Ioi T) q v u := by
  exact ⟨⟨s.run.mass,isOpen_Ioi,isPreconnected_Ioi,fun t e=>s.run.apart t (h e),
    fun t e=>s.run.first t (h e),fun t e=>s.run.second t (h e)⟩,
    eventually_gt_atTop T,s.away,s.limit⟩

lemma cell (s : Separate m I q v u) (l : Gives m q u b)
    (start : L.res u=0) (fits : ∀ W,L.res W=0 → L.res (force m W)=0)
    (h : L.res b=0) : ∀ᶠ t in atTop,L.res (q t)=0 := by
  apply lock s start fits
  have d := (L.res.continuous.tendsto _).comp l.tend
  simpa only [Function.comp_def,corrected,map_add,map_sub,map_smul,start,fits u start,
    smul_zero,sub_zero,add_zero,h] using d

namespace Mode
variable (p : Mode m u b L x y z k a c)
include p

lemma companion (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) :
    ∃ T q' v', Shadow.Duo m (Ioi T) q v q' v' u b (L.project b) := by
  obtain ⟨T,q',v',w,h⟩ := Outbound.prescribe p.pitch.mass p.pitch.disjoint (L.project b)
  obtain ⟨D,d⟩ := eventually_atTop.mp (s.late.and w.late)
  refine ⟨D,q',v',tail s (fun _ t=>(d _ (le_of_lt t)).1),tail w (fun _ t=>(d _ (le_of_lt t)).2),
    l,h,e,?_⟩
  exact (cell w h p.pitch.fit (fun _ r=>p.closed s l e r) (L.closed _)).mono
    fun t z=>stage ((L.fixed _).mp z)

lemma column (i : ι) : L.res b i ⬝ᵥ z=0 := by
  rw [L.drop]
  exact (p.pitch.hX.both p.pitch.hX (Z:=angle b z) (p:=1) (r:=0)
    (fun i j=>by rw [p.tilt i j,one_mul,zero_mul,add_zero])) i

lemma diffNormal (i : ι) : L.project b i ⬝ᵥ z=b i ⬝ᵥ z := by
  apply Eq.symm
  rw [←sub_eq_zero,←sub_dotProduct]
  exact p.column i

lemma diffY (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (i : ι) : angle (L.res b) y i=0 := by
  rw [angle,L.drop]
  exact p.intercept s l e p.tilt (p.horizontal s l e) (p.vertical s l e) i

lemma resolved (s : Separate m I q v u) (l : Gives m q u b)
    (e : ∀ᶠ t in atTop,leanOn (q t)) (i : ι) : L.res b i=angle (L.res b) x i • x := by
  have g := p.axes (L.res b i) (p.column i)
  have j : L.res b i ⬝ᵥ y=0 := p.diffY s l e i
  rwa [j,zero_smul,zero_add] at g

end Mode

end Oar
