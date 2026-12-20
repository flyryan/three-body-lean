module

public import LineSeries.Layer

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R]
variable {d : Seed R} {p q : Tape R} {c : Col}

variable {a b e : R} {K W B Z Y : Pairs R} {X U V T : Vec R}

/-- Fold the edge forces, always subtracting the force at label zero. -/
def atBody (μ : Vec R) (Y : Pairs R) (i : Label) := ∑ j, μ j * Y i j
def sumEdges (μ : Vec R) (Y : Pairs R) : Vec R := fun i=>atBody μ Y i-atBody μ Y 0

lemma sum_edges (μ : Vec R) (k : Pairs R) (x : Vec R) :
    act μ k x = sumEdges μ (k * diff x) := by
  funext i
  simp only [act_entry,accel,atBody,sumEdges,Pi.mul_apply,diff,mul_assoc]

def ValidEdges (X T : Vec R) (W : Pairs R) : Prop :=
  ∀ i j : Label, i≠j → diff X i j * W i j = diff T i j

def ValidSquare (X : Vec R) (Z : Pairs R) : Prop :=
  ∀ i j : Label, i≠j → Z i j * (diff X i j)^2=1

def angles (d : Seed R) (T : Vec R) : Pairs R :=
  fun i j=>diff T i j*diff d.X i j*d.sq i j

lemma ValidSquare.edges (q : ValidSquare d.X d.sq) (T : Vec R) :
    ValidEdges d.X T (angles d T) := by
  intro i j h
  rw [angles]
  linear_combination diff T i j * q i j h

lemma Tube.drop (u : Tube e X T V) (g : ValidEdges X T W) :
    Layer e W (diff X) (diff V) := by
  obtain ⟨r,s,h,rfl⟩:=u
  refine ⟨r,s,diff h,fun i j d=>?_⟩
  rw [show diff X i j * (r+e*s*W i j)=r*diff X i j + e*s*diff T i j by
    linear_combination e*s*g i j d]
  simp only [diff,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

lemma layered (u : Layer e W (K * diff X) (B * diff V))
    (g : ValidEdges X T W) (μ : Vec R) :
    Tube e (act μ K X) (act μ K T) (act μ B V) := by
  obtain ⟨r,s,h,w⟩:=u
  let C : Pairs R := fun i j=>if i=j then 0 else h i j
  have f (i j : Label) : (B*diff V) i j =
      r*(K*diff X) i j + e*s*(K*diff T) i j + e^2 * C i j := by
    dsimp only [C]
    split
    next t => simp [t,diff]
    next t =>
      rw [w i j t]
      simp only [Pi.mul_apply]
      linear_combination K i j*e*s*(g i j t)
  have u (i : Label) : atBody μ (B*diff V) i =
      r*atBody μ (K*diff X) i + e*s*atBody μ (K*diff T) i + e^2*atBody μ C i := by
    simp only [atBody,Finset.mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [f]
    ring
  refine ⟨r,s,sumEdges μ C,?_⟩
  rw [sum_edges,sum_edges,sum_edges]
  funext i
  simp only [sumEdges,Pi.add_apply,Pi.smul_apply,smul_eq_mul,u]
  ring

structure Preserves (μ : Vec R) (K : Pairs R) (X T : Vec R) : Prop where
  axis : ∃ r:R, act μ K X=r • X
  across : ∃ r s:R, act μ K T=r • X+s • T

lemma Tube.transfer {μ : Vec R} (u : Tube e X T V) (g : ValidEdges X T W)
    (d : Preserves μ K X T) (h : Layer e W K B) : Tube e X T (act μ B V) := by
  obtain ⟨r,s,p,f⟩:=layered (h.mul (u.drop g)) g μ
  obtain ⟨r₁,z⟩:=d.axis
  obtain ⟨r₂,r₃,y⟩:=d.across
  rw [f,z,y]
  exact ⟨r*r₁+e*s*r₂,s*r₃,p,by module⟩

end LineSeries
