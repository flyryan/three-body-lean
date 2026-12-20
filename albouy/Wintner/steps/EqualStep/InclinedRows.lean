module

public import EqualStep.InclinedPivot
public import EqualStep.Inclined8
public import EqualStep.Inclined9
public import EqualStep.Inclined10

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

namespace Inclined
set_option exponentiation.threshold 1024
open Check8 in
lemma rows (k : Trial r a t p w) (q : cutP t r=0) (f : factor a t≠0) :
    eval a t row8=0 ∧ eval a t row9=0 ∧ eval a t row10=0 := by
  have g := pitch_eq k q f
  subst p
  have h := norm_eq k q f
  subst w
  let V:=[a,t]
  have i : Sound panel V m a := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have j : Sound panel V x t := by
    apply (generator _ _ _).congr;norm_num [V,panel,tag]
  have u:=i.mapQ j pitchLaw
  have v:=i.mapQ j normLaw
  refine ⟨k.read q f i j u v (i.mat j row8) (l:=-37) (m:=8973964339200)
      (n:=6) (by decide) (by decide) Check8.ok,?_,?_⟩
  · exact k.read q f i j u v (i.mat j row9) (l:=37) (m:=2212333480614297600)
      (n:=7) (by decide) (by decide) Check9.ok
  · exact k.read q f i j u v (i.mat j row10) (l:=-37) (m:=2386134398851356819456000)
      (n:=8) (by decide) (by decide) Check10.ok
end Inclined

end EqualStep.Pack
