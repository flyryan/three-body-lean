module

public import LineSeries.Realize

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open IsLocalRing
variable {A : ValuationSubring ℝ}
variable {μ X : Vec ℝ} {j₂ j₃ l a b t p g : ℝ} {b' t' p' : F} {d : Seed A}
local notation "X₀" => (sites j₂ j₃)
local notation "T₀" => (EqualStep.shape 1 t)


/-- A nonzero homogeneous coordinate quadruple, with weight two on the last entry. -/
def OpenTuple [Zero R] (a e u z : R) : Prop := ¬(a=0 ∧ e=0 ∧ u=0 ∧ z=0)

structure PlaceScale (A : ValuationSubring ℝ) (a p g : ℝ) (x e u z : A) : Prop where
  fixed : e≠0
  scale : A.subtype x=A.subtype e*a
  pitch : A.subtype u=A.subtype e*p
  trans : A.subtype z=(A.subtype e*g)^2
  open_tuple : OpenTuple (residue A x) (residue A e) (residue A u) (residue A z)

lemma normalize (A : ValuationSubring ℝ) (a p g : ℝ) :
    ∃ x e u z : A, PlaceScale A a p g x e u z := by
  obtain ⟨s,hn,r,h,i,v⟩:=LineGuard.scale A ![a,1,p,g] ⟨1,one_ne_zero⟩
  obtain ⟨x,hx,rx⟩:Over A (s*a) (r 0):=h 0
  obtain ⟨e,he,re⟩:Over A (s*1) (r 1):=h 1
  obtain ⟨u,hu,ru⟩:Over A (s*p) (r 2):=h 2
  obtain ⟨z,hz,rz⟩:Over A ((s*g)^2) (r 3^2):=(h 3).pow 2
  rw [mul_one] at he
  subst s
  refine ⟨x,e,u,z,fun q=>hn (by rw [q,map_zero]),hx,hu,hz,?_⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  rw [rx] at h₁
  rw [re] at h₂
  rw [ru] at h₃
  rw [rz] at h₄
  have b : r 3=0 := Classical.byContradiction (fun h=>pow_ne_zero 2 h h₄)
  have q : r i=0 := by fin_cases i <;> assumption
  exact zero_ne_one (q.symm.trans v)

lemma embedding (A : ValuationSubring ℝ) : Function.Injective A.subtype :=
  fun _ _ e=>Subtype.ext e

variable {x e u z : A}
lemma PlaceScale.nscale (s : PlaceScale A a p g x e u z) (ha : a≠0) : x≠0 := by
  have he : A.subtype e ≠0 := fun h=>s.fixed (embedding A (h.trans (map_zero _).symm))
  intro h
  exact mul_ne_zero he ha (s.scale.symm.trans (by rw [h,map_zero]))

lemma PlaceScale.quiet (s : PlaceScale A a p g x e u z) (h : p=0) : u=0 :=
  embedding A (by rw [s.pitch,h,mul_zero,map_zero])

end LineSeries
