module

public import LineSeries.Launch

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open IsLocalRing
variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 67]
variable {μ X : Vec ℝ} {j₂ j₃ l a b t p g : ℝ} {b' t' p' : F} {d : Seed A}
local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (EqualStep.shape 1 t)
local notation "deg" => (prime (FieldAt A))

/-- Necessary equations at the reduced point. The pitch U and the squared
transverse speed Z can be replaced by any bivariate polynomial with the given
value there. -/
structure Candidate {K : Type} [Field K] (d : Seed K) (flat : Prop)
    (x e u z : K) : Prop where
  open_tuple : OpenTuple x e u z
  fixed : flat → u=0
  test : ∀ {n k : ℕ}, 4≤n → n≤9 → (k=1 ∨ (k=2 ∧ n%2=0 ∧ flat)) →
    ∀ {U Z W : Bi K}, (flat → U=0) →
    Bi.plug x e U=u → Bi.plug x e Z=z →
    output (d.expand U Z) n=Bi.E^3 * Bi.A^k * W → Bi.plug x e W=0

def Possible (K : Type) [Field K] [CharP K 67] (b t p : F) (flat : Prop) : Prop :=
  ∃ x e u z : K, Candidate ((demo b t p).map (prime K)) flat x e u z

lemma candidate {r : ℝ} (c : Family μ j₂ j₃ l a b 1 t p g) (bal : Balanced μ j₂ j₃ l)
    (s : GridAt A μ X₀ l) (hb : Red A b b') (ht : Red A t t') (hr : Red A r p')
    (h : b=0 ∨ (b=1/2 ∧ r=0 ∧ bend X₀ T₀ (gravity μ X₀)=0))
    (i : b=0 → p=r) : Possible (FieldAt A) b' t' p' (b=0) := by
  obtain ⟨d,w,q⟩:=make_seed s hb ht hr
  obtain ⟨x,e,u,z,v⟩:=normalize A a (p-r) g
  have F₀ := frame_real s bal hb ht h w
  have j : b=0 → u=0 := fun y=>v.quiet (sub_eq_zero.mpr (i y))
  refine ⟨_,_,_,_,v.open_tuple,fun y=>by rw [j y,map_zero],?_⟩
  intro n k hn hn' index U Z W t₀ hu hz row
  rw [←q] at row
  exact F₀.test (residue A) residue_surjective (v.nscale c.scale) v.fixed j hn index
    (vanishing w v c hn') t₀ hu hz row

end LineSeries
