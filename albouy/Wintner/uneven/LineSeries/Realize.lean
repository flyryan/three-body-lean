module

public import LineSeries.Tables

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

lemma full_edges (s : GridAt A μ X l) (i j : Label) :
    Red A (baseEdges X i j) (inverses i j) := by
  by_cases e : i=j
  · subst j
    simpa [baseEdges,inverses,lengths] using (Red.zero (A:=A))
  · exact s.edges i j e

lemma full_sq (s : Image A X grid) (i j : Label) :
    Red A ((diff X i j)^2)⁻¹ ((diff grid i j)^2)⁻¹ := by
  by_cases e : i=j
  · subst j
    simpa [diff] using (Red.zero (A:=A))
  · exact inverse (((s j).sub (s i)).pow 2) (pow_ne_zero _ (grid_ne i j e))

lemma make_seed (s : GridAt A μ X l) (hb : Red A b b') (ht : Red A t t')
    (hp : Red A p p') :
    ∃ d : Seed A, d.map A.subtype=template μ X (baseEdges X) l b t p ∧
      d.map (residue A)=(demo b' t' p').map deg := by
  have t0 := Image.shape_at Red.one ht
  choose x gx rx using s.atX
  choose u gu ru using t0.scale hb
  choose y gy ry using (s.atX.scale hp).add t0
  choose m gm rm using s.atM
  choose c gc rc using full_edges s
  choose k gk rk using full_sq s.atX
  choose r gr rr using rate_match A
  choose v gv rv using shift_match s.atL
  choose w gw rw' using influence_match A
  refine ⟨⟨x,u,y,m,c,k,0,0,r,v,w⟩,?_,?_⟩
  · simp only [Seed.map,template,gx,gu,gy,gm,gc,gk,gr,gv,gw,map_zero,EqualStep.shape]
  · simp only [Seed.map,demo,template,rx,ru,ry,rm,rc,rk,rr,rv,rw',map_zero]

end LineSeries
