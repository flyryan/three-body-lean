module

public import EqualStep.Formula

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

lemma Given.force_zero {n : ℕ} {x : Wire} {v : ℝ}
    (g : Given s X d r a β δ t p w) (k : Script r a β δ t p w J P L N)
    (h : Sound s X x v) (ok : expected s d n x=true) :
    v=0 := (Sound.eq (g.probe k n) h ok).symm

noncomputable def cutP (t r : ℝ) := (t-2)*(85*t-33)*r+(189-137*t)
noncomputable def cutJ (t r : ℝ) :=
  r*(t*(t*(4025*t-6466)-6237)+6138)+(t*(4691*t-19728)+17577)

def testP (s : Site) (d : Data) (ρ : Wire) :=
  let t:=d.tip
  total (times s (times s (sub t (constant s 2))
    (sub (scale s 85 t) (constant s 33))) ρ)
    (sub (constant s 189) (scale s 137 t))

def testJ (s : Site) (d : Data) (ρ : Wire) :=
  let t:=d.tip
  let r:=ρ
  let f:=sub (times s t (sub (scale s 4025 t) (constant s 6466))) (constant s 6237)
  let g:=total (times s t f) (constant s 6138)
  let h:=total (times s t (sub (scale s 4691 t) (constant s 19728))) (constant s 17577)
  total (times s r g) h

def test4 (s : Site) (d : Data) (ρ : Wire) := mulQ s (-7) 12 (times s (times s d.mass d.shear) (testP s d ρ))

def test5 (s : Site) (d : Data) (ρ : Wire) :=
  let v:=sub (scale s 4 (times s d.shear d.shear)) (constant s 1)
  let l:=total (scale s 252 d.pitch)
    (scale s 36029 (times s (times s d.mass d.shear) (total ρ (constant s 1))))
  mulQ s 1 1728 (times s d.mass (sub (scale s 3 (times s v (testJ s d ρ))) (times s (testP s d ρ) l)))

variable (g : Given s X d r a β δ t p w)
variable {ρ : Wire} (i : Sound s X ρ r)
include g i

lemma Given.testP : Sound s X (Pack.testP s d ρ) (cutP t r) := by
  have h:=(((g.tip.diff (const s X 2)).multiply
    ((g.tip.scaleBy 85).diff (const s X 33))).multiply i).add
    ((const s X 189).diff (g.tip.scaleBy 137))
  simpa only [Pack.testP,cutP,Int.cast_ofNat] using h

lemma Given.testJ : Sound s X (Pack.testJ s d ρ) (cutJ t r) := by
  have f:=(g.tip.multiply ((g.tip.scaleBy 4025).diff (const s X 6466))).diff (const s X 6237)
  have b:=(g.tip.multiply f).add (const s X 6138)
  have c:=(g.tip.multiply ((g.tip.scaleBy 4691).diff (const s X 19728))).add (const s X 17577)
  simpa only [Pack.testJ,cutJ,Int.cast_ofNat] using (i.multiply b).add c

lemma Given.test4 :
    Sound s X (Pack.test4 s d ρ) (-7/12*(a*β*cutP t r)) := by
  simpa only [Pack.test4,Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat] using
    ((g.mass.multiply g.shear).multiply (g.testP i)).fraction (-7) 12

lemma Given.test5 :
    Sound s X (Pack.test5 s d ρ) (1/1728*(a*(3*((4*(β*β)-1)*cutJ t r)-
      cutP t r*(252*p+36029*(a*β*(r+1)))))) := by
  have v:=((g.shear.multiply g.shear).scaleBy 4).diff (const s X 1)
  have l:=(g.pitch.scaleBy 252).add (((g.mass.multiply g.shear).multiply
    (i.add (const s X 1))).scaleBy 36029)
  have q:=(g.mass.multiply (((v.multiply (g.testJ i)).scaleBy 3).diff
    ((g.testP i).multiply l))).fraction 1 1728
  simpa only [Pack.test5,Int.cast_one,Int.cast_ofNat,Nat.cast_ofNat] using q

end EqualStep.Pack
