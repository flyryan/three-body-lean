module

public import LineFibre.Physical

@[expose] public section
namespace LineFibre
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial LinePorts EqualStep
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open Tilt Horizon Set Filter Topology Strait
variable {m : Col} {I : Set ℝ} {Q V₀ : ℝ → Row Label ℝ} {U B : Row Label ℝ}
  {x y z : Tilt.V ℝ} {α γ u v ν σ p δ t l ω : ℝ}

open LineNormal LineCensus
variable {G : ℝ} {π : Order} {r : ℝ}

def rowOf (π : Order) (r : ℝ) :=
  Chords.speed (LineGuard.sites r (r+2) ∘ π.symm)

lemma apart_row (π : Order) (d : 2<r) : Four.Apart (rowOf π r) := by
  have k:=(LineOpen.increasing d (show r<r+2 by linarith)).injective.comp π.symm.injective
  exact fun i j p e=>p (k (congrFun e 2))

lemma symmetric_row (d : 2<r) (h : m (π 0)=m (π 3) ∧ m (π 1)=m (π 2)) :
    Compass.Moves m (rowOf π r) := by
  let X:=LineGuard.sites r (r+2)
  have a : Four.Apart (Chords.speed X) := by
    have f:=(LineOpen.increasing d (show r<r+2 by linarith)).injective
    exact fun i j p e=>p (f (congrFun e 2))
  have b (i : Label) : X (EqualStep.flip i)+X i=r+2 := by
    fin_cases i <;> simp [X,LineGuard.sites,EqualStep.flip,Fin.revPerm,Fin.rev]
    ring
  have v : Compass.Moves (m ∘ π) (Chords.speed X) := by
    refine ⟨EqualStep.flip,⟨0,a _ _ (by decide)⟩,EqualStep.pair_iff.mpr h,fun i j=>?_⟩
    rw [axis_edge,axis_edge,show X (EqualStep.flip i)-X (EqualStep.flip j)=-(X i-X j) by
      linarith [b i,b j],abs_neg]
  have t:=move_permute π.symm v
  rw [show (m ∘ π) ∘ π.symm=m by funext i; simp] at t
  exact t

def Changing (m : Col) (U : Row Label ℝ) (w : PathPair) :=
  ∃ a, Separate m (Ioi a) w.1 w.2 U ∧ (∀ t∈Ioi a,leanOn (w.1 t)) ∧ ¬Plane (Ioi a) w.1

theorem spread (g : 0<G) (p : ∀ i,0<m i)
    (h : m (π 0)=m (π 3) ∧ m (π 1)=m (π 2)) (d : 2<r) :
    ∃ w, Changing (fun i=>G*m i) (rowOf π r) w := by
  have a:=apart_row π d
  obtain ⟨T,q,v,b⟩:=Compass.sufficient g p (.inl a) (axis_flat _) (symmetric_row d h)
  exact ⟨(q,v),T,⟨b.physical,eventually_gt_atTop T,a,b.linear⟩,b.planar,b.changes⟩

end

end LineFibre
