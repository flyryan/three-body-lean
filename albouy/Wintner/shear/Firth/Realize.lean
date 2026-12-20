module

public import Firth.Balance
public import Strait.Launch

@[expose] public section
noncomputable section
namespace Firth
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset Strait
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable [Fintype ι]
open scoped ContDiff
variable {f₁ f₂ : ℝ→ℝ}

variable {U W : ℝ → ps} {f₃ : ℝ → ℝ} {n : ℕ}
variable {pp bb dd : ℝ → ι → ps} {jj : ℝ → ι → ι → ps}
variable {μ : ℝ}
open Chords

lemma stays (p : Design m X Y a o c) (t : ℝ)
    (s : Separate m I q v (speed (Beam.cast X Y t)))
    (l : Gives m q (speed (Beam.cast X Y t)) (startRate X Y t β)) :
    ∀ y∈I, Model (q y) a o c X Y ∧ Model (v y) a o c X Y := by
  let L : Grid ι := ⟨o,a,c,X,Y,p.normalized.1,p.normalized.2.1,p.normalized.2.2.2.2.1,
    p.normalized.2.2.2.2.2,p.normalized.2.2.1,p.normalized.2.2.2.1⟩
  have base := (L.fixed _).mpr (launch_model p t)
  have begin := (L.fixed _).mpr (model_rate p t β)
  have inv : ∀ W : Row ι ℝ,L.res W=0 → L.res (force m W)=0 :=
    fun W h=>(L.fixed _).mpr (p.closed ((L.fixed _).mp h))
  have h := (L.res.continuous.tendsto _).comp l.tend
  simp only [Function.comp_def,corrected,map_add,map_sub,map_smul,begin,base,
    inv _ base,smul_zero,sub_zero,add_zero] at h
  obtain ⟨T,w⟩ := eventually_atTop.1 (lock s base inv h)
  obtain ⟨d,hd,lt⟩ := (s.late.and (eventually_gt_atTop T)).exists
  refine p.propagate s.run hd ((L.fixed _).mp (w d lt.le)) ((L.fixed _).mp ?_)
  have z : HasDerivAt (fun _ : ℝ=> (0:Row ι ℝ)) (L.res (v d)) d :=
    (L.res.hasFDerivAt.comp_hasDerivAt d (s.run.first d hd)).congr_of_eventuallyEq
      ((lt_mem_nhds lt).mono fun j l => (w j l.le).symm)
  exact z.unique (hasDerivAt_const _ _)

lemma moves (p : Design m X Y a o c) (t : ℝ)
    (s : Separate m I q v (speed (Beam.cast X Y t)))
    (l : Gives m q (speed (Beam.cast X Y t)) (startRate X Y t β)) : ¬Plane I q := by
  intro h
  obtain ⟨n,k,w,g⟩ := common s l h
  obtain ⟨ax,ay,bx,by0,cx,cy⟩ := p.normalized
  have e := w a o
  have f := g a o
  have j := g c o
  simp [startRate,speed,Beam.cast,ax,ay,bx,by0,cx,cy] at e f j
  apply k
  ext i
  fin_cases i
  · simp [e,f] at j
    exact j
  · exact f
  exact e


/-- A moving plane and distinct collinear central limiting velocities,
with the requested shear. No condition on the exceptional list in examples. -/
def Reach (m : ι→ℝ) (β : ℝ) := ∃ T q v u b μ,
  Separate m (Ioi T) q v u ∧ (∀ t∈Ioi T,leanOn (q t)) ∧ ¬Plane (Ioi T) q ∧
  Straight u ∧ CenteredLine m u μ ∧ Gives m q u b ∧ Slope u b β

theorem example_at {G : ℝ} (hG : 0<G) (hm : ∀ i,0<m i)
    (d : Design m X Y a o c) (β : ℝ) : Reach (fun i=>G*m i) β := by
  have f := d.scale G
  have p (i : ι) := mul_pos hG (hm i)
  obtain ⟨s,_,k,μ,r⟩ := central_projection f p
  obtain ⟨T,q,v,h,l⟩ := Outbound.prescribe p (away_speed k) (startRate X Y s β)
  exact ⟨T,q,v,_,_,μ,h,fun t e => stage (stays f s h l t e).1,
    Firth.moves f s h l,straight_speed _,r,l,first_slope o X Y s β⟩

theorem mass_test {G : ℝ} (N : 3<Fintype.card ι) (g : 0<G) (h : ∀ i,0<m i)
    (w : Regular ((Fintype.card ι).choose 2) β) :
    Reach (fun i => G*m i) β ↔ Pairs m ∨ Six m := by
  constructor
  · rintro ⟨T,q,v,u,b,μ,s,f,np,_,_,l,k⟩
    have t := affine s ((eventually_gt_atTop T).mono f) np l k w
    exact (Chords.mass_test N g h).mp ⟨_,q,v,s.run,np,t⟩
  intro e
  obtain ⟨a,o,c,X,Y,d⟩ := supports_iff.mpr e
  exact Firth.example_at g h d β

theorem all_shears {G : ℝ} (N : 3<Fintype.card ι) (g : 0<G) (h : ∀ i,0<m i) :
    (∀ β : ℝ,Reach (fun i => G*m i) β) ↔ Pairs m ∨ Six m := by
  constructor
  · intro w
    obtain ⟨β,a⟩ := (finite_bad ((Fintype.card ι).choose 2)).exists_notMem
    exact (mass_test N g h (not_not.mp a)).mp (w β)
  intro e β
  obtain ⟨a,o,c,X,Y,d⟩ := supports_iff.mpr e
  exact example_at g h d β


#print axioms Firth.mass_test
#print axioms Firth.all_shears

end Firth
