module

public import EqualStep.Distance

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four Tilt
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))
variable {s : Site} {X : List ℝ} {x y z : Wire} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}
  {n m k : ℕ} {i j : Label} {f g : Jet} {b c : ps} {q : Rows}

variable (h : Given s X d r a β δ t p w)
include h

lemma Given.mass_ok (j : Label) :
    Sound s X (massAt s d j) (wt a r j) := by
  have k:=h.mass.scaleBy 63
  have l:=h.mass.scaleBy 22
  have y:=h.right.scaleBy 63
  have z:=h.right.scaleBy 22
  fin_cases j
  · exact k.congr (by norm_num [wt,weights];ring)
  · exact (l.add y).congr (by norm_num [wt,weights];ring)
  · exact (k.add z).congr (by norm_num [wt,weights];ring)
  · exact y.congr (by norm_num [wt,weights];ring)

lemma Given.gravity :
    Sound s X (Pack.gravity s d) (a * radial r) := by
  refine ((h.mass.add h.right).fraction 151 8).congr ?_
  norm_num [radial]
  ring

lemma Given.shape (i : Label) :
    Sound s X (four (constant s 0) (constant s 0) d.delta d.tip i) (shape δ t i) := by
  fin_cases i
  · exact Sound.zero _ _
  · exact Sound.zero _ _
  · exact h.delta
  · exact h.tip

omit h in
lemma index_ok (s : Site) (X : List ℝ) (i : Label) :
    Sound s X (constant s i.val) (idx i) := by simpa [idx] using const s X i.val

omit h in
lemma two {f : Jet} (a : Sound s X (f 0) (cf 0 b)) (z : Sound s X x (cf 1 b)) :
    Agrees s X 1 (advance f 0 x) b :=
  Agrees.more (n:=0) (fun i k => by rwa [Nat.eq_zero_of_le_zero k]) z

lemma Given.seed (k : Script r a β δ t p w J P L N) :
    MatrixAt s X 1 (initial s d) P L N := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · apply two
    · rw [k.first.start]; exact index_ok _ _ _
    · rw [k.first.offset]; exact h.shear.multiply (h.shape i)
  · apply two
    · rw [k.second.start]; exact Sound.zero _ _
    · rw [k.second.offset]; exact (h.pitch.multiply (index_ok _ _ _)).add (h.shape i)
  · apply two
    · rw [k.third.start]; exact Sound.zero _ _
    · rw [k.third.offset]; exact index_ok _ _ _

end EqualStep.Pack
