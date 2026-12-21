module

public import LineFibre.Tag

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
variable {G : ℝ}

lemma identity (w : PathPair) : Matches w.1 w.2 w.1 w.2 := by
  let S : Shift:=⟨1,one_pos,ContinuousLinearMap.id ℝ _,fun _=>rfl,0,0,0⟩
  refine ⟨S,Eventually.of_forall fun t=>?_⟩
  constructor <;> funext i <;> simp [Shift.posAt,Shift.velAt,Shift.send,Shift.atDate,S]

/-- For each pair of equal pairs, a continuum of actual turning tails.
The same label order works for the entire family. Any representative
of the late motion determines the parameter uniquely. -/
theorem continuum (g : 0<G) (k : ∀ i,0<m i) (n : Paired m) :
    ∃ (π : Order) (f : ℝ→PathPair),Function.Injective f ∧ ∀ r : ℝ,
      Changing (fun i=>G*m i) (rowOf π (Real.exp r+2)) (f r) ∧
      Straight (rowOf π (Real.exp r+2)) ∧
      ∀ z : PathPair, Matches (f r).1 (f r).2 z.1 z.2 → tag π z=Real.exp r+2 := by
  obtain ⟨π,a,b⟩:=n.sort
  have d (r : ℝ) : 2<Real.exp r+2 := lt_add_of_pos_left _ (Real.exp_pos _)
  choose f e using fun r=>spread g k (π:=π) ⟨a,b⟩ (d r)
  refine ⟨π,f,?_,fun r=>⟨e r,axis_line _,fun z h=>read_tag (d r) (e r) h⟩⟩
  intro r s u
  have y:=read_tag (d r) (e r) (identity _)
  rw [u,read_tag (d s) (e s) (identity _)] at y
  exact Real.exp_injective (add_right_cancel y.symm)

lemma unbounded (g : 0<G) (k : ∀ i,0<m i) (n : Paired m)
    (L : Finset PathPair) :
    ∃ U w,Changing (fun i=>G*m i) U w ∧ Straight U ∧ ¬Covers L w.1 w.2 := by
  obtain ⟨π,a,b⟩:=n.sort
  obtain ⟨t,q⟩:=(L.image (tag π)).finite_toSet.bddAbove
  obtain ⟨r,f⟩:=exists_gt (max t 2)
  have d:=(le_max_right t 2).trans_lt f
  obtain ⟨w,p⟩:=spread g k (π:=π) ⟨a,b⟩ d
  refine ⟨_,w,p,axis_line _,?_⟩
  rintro ⟨z,c,h⟩
  have y:=q (show tag π z∈(L.image (tag π) : Finset ℝ) from Finset.mem_image_of_mem _ c)
  rw [read_tag d p h] at y
  exact (not_le.mpr ((le_max_left t 2).trans_lt f)) y

/-- The exact mass condition for the existence of any finite list.
The bound 672 is sufficient. No optimality of this number is asserted. -/
theorem finite_iff (g : 0<G) (k : ∀ i,0<m i) :
    (∃ c : ℕ, FiniteList (fun i=>G*m i) c) ↔ ¬Paired m := by
  refine ⟨?_,fun n=>⟨672,unpaired g k n⟩⟩
  rintro ⟨c,L,_,h⟩ n
  obtain ⟨U,w,⟨a,b,e,o⟩,s,v⟩:=unbounded g k n L
  exact v (h b (b.late.mono e) s o)

#print axioms continuum
#print axioms finite_iff

end

end LineFibre
