module

public import Strait.Answer
public import Beam.Design

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

lemma local_ode {m : ι → ℝ} (hm : ∀ i, 0 < m i)
    (x y : Row ι ℝ) (hx : Four.Apart x) :
    ∃ I q v, (0:ℝ) ∈ I ∧ Four.Physical m I q v ∧ q 0 = x ∧ v 0 = y := by
  obtain ⟨z,hz,a,ha,d⟩ :=
    (Four.law m (x:=(x,y)) hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  let q := fun t => (z t).1
  let v := fun t => (z t).2
  have eq : q 0 = x := congrArg Prod.fst hz
  have vel : v 0 = y := congrArg Prod.snd hz
  let J := Ioo (0-a) (0+a)
  have h : (0:ℝ) ∈ J := ⟨by linarith,by linarith⟩
  have cq : ContinuousAt q 0 := (d 0 h).continuousAt.fst
  have u := open_apart (q:=q) (u:=0) (eq.symm ▸ hx) cq
  have l : ∀ᶠ t in 𝓝 (0:ℝ), t ∈ J ∧ Four.Apart (q t) :=
    (eventually_mem_set.mpr (isOpen_Ioo.mem_nhds h)).and u
  obtain ⟨r,s,mem,g⟩ := mem_nhds_iff_exists_Ioo_subset.mp l
  refine ⟨Ioo r s,q,v,mem,⟨hm,isOpen_Ioo,isPreconnected_Ioo,fun _ e => (g e).2,?_,?_⟩,
    eq,vel⟩
  · intro t e
    exact (ContinuousLinearMap.fst ℝ (Row ι ℝ) (Row ι ℝ)).hasFDerivAt.comp_hasDerivAt t (d _ (g e).1)
  · intro t e
    exact (ContinuousLinearMap.snd ℝ (Row ι ℝ) (Row ι ℝ)).hasFDerivAt.comp_hasDerivAt t (d _ (g e).1)


open Chords

def startRate (X Y : ι→ℝ) (s β : ℝ) : Row ι ℝ :=
  fun i=>![Y i,Beam.cast X Y s i,β*Y i]

omit [Fintype ι] in
lemma model_rate (p : Design m X Y a o c) (s β : ℝ) :
    Model (startRate X Y s β) a o c X Y := by
  obtain ⟨e,f,g,h,r,w⟩ := p.normalized
  intro i
  ext j
  fin_cases j <;> simp [startRate,Beam.cast,e,f,g,h,r,w] <;> ring

omit [Fintype ι] in
lemma first_slope (o : ι) (X Y : ι→ℝ) (s β : ℝ) :
    Slope (speed (Beam.cast X Y s)) (startRate X Y s β) β := by
  refine ⟨o,![0,0,1],![1,0,0],![0,1,0],0,1,?_,?_,one_pos,?_,?_⟩
  · intro i j
    ext k
    fin_cases k <;> simp [Beam.angle,speed]
  · constructor <;> norm_num [cross_apply,Matrix.vec3_dotProduct]
  · ext i
    simp [axis,startRate,speed]
  intro i j
  simp [axis,startRate,speed]
  ring

end Strait
