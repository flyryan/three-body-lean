module

public import LineBridge.Transfer
public import LinePencil.Narrow

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open Tilt Horizon Beam Strait Firth Set Filter Topology
variable {m : Label→ℝ} {Q V₀ : ℝ→Four.Row Label ℝ} {u b : Four.Row Label ℝ}
  {I : Set ℝ} {o : Label} {x y z : Tilt.V ℝ} {α β γ μ ν : ℝ} {σ : Equiv.Perm Label}
  {D η δ p t ρ ζ : ℝ}
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))

open EqualStep

lemma equal_edges {x y : Label→ℝ} (h : Chords.Placed x y u)
    (ex : x (σ 3)-x (σ 2)=x (σ 1)-x (σ 0))
    (ey : y (σ 3)-y (σ 2)=y (σ 1)-y (σ 0)) :
    Echoes (u ∘ σ) := by
  obtain ⟨A,B,f⟩:=h
  have h₀ : u (σ 3)-u (σ 2)=u (σ 1)-u (σ 0):=by rw [f,f,ex,ey]
  unfold Echoes
  simp only [Function.comp_apply]
  exact (show _=u (σ 3)-u (σ 2)+(u (σ 2)-u (σ 0)) by abel).trans (by rw [h₀])

def back (σ : Equiv.Perm Label) : Equiv.Perm Label :=
  σ.symm.trans (EqualStep.flip.trans σ)

lemma at_back (i : Label) : back σ (σ i)=σ (EqualStep.flip i) := by simp [back]

lemma to_back (h : Echoes (u ∘ σ)) : Linked (back σ) 0 false u := by
  intro i j
  obtain ⟨a,rfl⟩:=σ.surjective i
  obtain ⟨b,rfl⟩:=σ.surjective j
  rw [at_back,at_back]
  exact h.link a b

lemma of_back (h : Linked (back σ) 0 false u) : Echoes (u ∘ σ) := by
  apply echoes_of_link
  intro i j
  simpa only [Function.comp_apply,at_back] using h (σ i) (σ j)

def horizontal : Label→ℝ := ![0,1,0,1]
def vertical : Label→ℝ := ![0,0,1,1]

lemma put (a : Echoes (u ∘ σ)) :
    Chords.Placed (horizontal ∘ σ.symm) (vertical ∘ σ.symm) u := by
  let A:=u (σ 1)-u (σ 0)
  let B:=u (σ 2)-u (σ 0)
  have e : u (σ 3)-u (σ 0)=A+B:=a
  have t (i : Label) : u i-u (σ 0)=(horizontal ∘ σ.symm) i • A+(vertical ∘ σ.symm) i • B := by
    obtain ⟨j,rfl⟩:=σ.surjective i
    rcases labels j with rfl|rfl|rfl|rfl <;>
      simp [horizontal,vertical,e,A,B]
  refine ⟨A,B,fun i j=>?_⟩
  rw [←sub_sub_sub_cancel_right (u i) (u j) (u (σ 0)),t,t,sub_smul,sub_smul]
  abel

lemma affine_of_echo (s : Separate m I Q V₀ u) (l : Gives m Q u b) (d : LineCensus.PairedOrder (m ∘ σ))
    (h : Echoes (u ∘ σ)) (k : Echoes (b ∘ σ)) : Chords.LocalAffine I Q := by
  have match₀ (i : Label) : m (back σ i)=m i := by
    obtain ⟨j,rfl⟩:=σ.surjective i
    rw [at_back]
    exact pair_iff.mpr d j
  have c:=s.symmetric l 0 match₀ (to_back h) (to_back k)
  obtain ⟨r,g⟩:=s.late.exists
  refine ⟨r,g,horizontal ∘ σ.symm,vertical ∘ σ.symm,?_⟩
  exact (s.run.open_time.eventually_mem g).mono fun a ha=>put (of_back (c a ha).1)

end LineBridge
