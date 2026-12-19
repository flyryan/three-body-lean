module

public import Oar.Motion
public import Lane.Answer
public import Outbound.Masses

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
variable {L : Grid ι} {W : Row ι ℝ} {Z : ι → ℝ} {a c : ℝ} {k : ℝ}

open Sail

open Ridge
variable {g : Profile} {o : ι}

theorem examples {G : ℝ} (N : 3<Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (same : ∃ i j,i≠j ∧ m i=m j) :
    ∃ T q v u, Separate (fun i=>G*m i) (Ioi T) q v u ∧
      (∀ t∈Ioi T,leanOn (q t)) ∧ ¬Plane (Ioi T) q ∧ breakUp (fun i=>G*m i) u := by
  by_cases n : 4<Fintype.card ι
  · exact (Lane.mass_test n hG hm).mpr same
  let π : Four.Label ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin];omega)
  obtain ⟨i,j,r,d⟩ := same
  have a : ∃ i j,i≠j ∧ (m ∘ π) i=(m ∘ π) j :=
    ⟨π.symm i,π.symm j,π.symm.injective.ne r,by simpa⟩
  obtain ⟨T,q,v,u,s,f,b,x,y,z⟩ := (Outbound.mass_test hG (m:=m ∘ π)
    (fun i=>hm (π i))).mpr a
  let M := fun i=>G*m i
  have w := transfer π.symm s
  have e : (fun i=>G*(m ∘ π) i) ∘ π.symm=M := by ext i;simp [M]
  rw [e] at w
  refine ⟨T,_,_,_,w,?_,?_,π,x,y,?_⟩
  · intro t ht
    obtain ⟨n,d,g⟩ := f t ht
    exact ⟨n,d,fun i j=>g (π.symm i) (π.symm j)⟩
  · rintro ⟨n,d,g⟩
    exact b ⟨n,d,fun t ht i j=>by simpa using g t ht (π i) (π j)⟩
  have idn : (u ∘ π.symm) ∘ π=u := by funext i;simp
  rw [←slice,←slice,←slice,←reorder,idn]
  exact z

/-- The reciprocity violation is possible for exactly those mass lists
that have a repeated entry. The constructed motions always fail the
affine acceleration test already on four labels. -/
theorem mass_test {G : ℝ} (N : 3<Fintype.card ι) (hG : 0<G) (hm : ∀ i,0<m i) :
    (∃ T q v u, Separate (fun i=>G*m i) (Ioi T) q v u ∧
      (∀ t∈Ioi T,leanOn (q t)) ∧ ¬Plane (Ioi T) q ∧ Skew (fun i=>G*m i) u) ↔
    ∃ i j, i≠j ∧ m i=m j := by
  constructor
  · rintro ⟨T,q,v,u,s,f,h,w⟩
    obtain ⟨τ,⟨i,d⟩,_,b,_⟩ := symmetry N hG hm s ((eventually_gt_atTop T).mono f) h w.excludes
    exact ⟨τ i,i,d,b i⟩
  intro pairs
  obtain ⟨T,q,v,u,s,f,h,w⟩ := examples N hG hm pairs
  exact ⟨T,q,v,u,s,f,h,reciprocal (slice_flat s ((eventually_gt_atTop T).mono f)) w⟩

#print axioms alternative
#print axioms classification
#print axioms symmetry
#print axioms moving_plane
#print axioms mass_test

end Oar
