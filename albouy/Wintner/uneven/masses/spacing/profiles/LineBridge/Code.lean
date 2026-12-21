module

public import LineBridge.Entries

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineJet

def code (U V a p w : ℝ) : Env
  | 5 => a
  | 7 => p
  | 11 => w
  | 13 => atPoint U V Pencil.l
  | 17 => atPoint U V Pencil.n
  | 19 => atPoint U V Pencil.k
  | 23 => atPoint U V Pencil.nt
  | 29 => atPoint U V Pencil.h
  | 31 => atPoint U V Pencil.j
  | 37 => ratio U V 4
  | 41 => ratio U V 5
  | 43 => atPoint U V Pencil.z
  | 47 => ratio U V 6
  | 53 => column U V (B U V 3) .first
  | 59 => column U V (B U V 3) .second
  | 61 => column U V (B U V 4) .first
  | 67 => column U V (B U V 4) .second
  | 71 => column U V (B U V 5) .first
  | 73 => column U V (B U V 5) .second
  | 79 => column U V (B U V 6) .first
  | 83 => column U V (B U V 6) .second
  | 89 => column U V (mixed U V 0) .first
  | 97 => column U V (mixed U V 0) .second
  | 101 => column U V (mixed U V 1) .first
  | 103 => column U V (mixed U V 1) .second
  | 107 => column U V (mixed U V 2) .first
  | 109 => column U V (mixed U V 2) .second
  | 113 => column U V (mixed U V 2) .third
  | _ => 0

variable {a p w : ℝ}

lemma values (g : Site U V) : Values (code U V a p w) U V :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,higher4 g,higher5 g,higher6 g⟩

open LineJet.Expr
variable (U V a p w : ℝ)

lemma key5 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 5)=a := atom5 _ r d

lemma key7 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 7)=p := atom7 _ r d

lemma key11 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 11)=w := atom11 _ r d

lemma key13 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 13)=atPoint U V Pencil.l := atom13 _ r d

lemma key17 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 17)=atPoint U V Pencil.n := atom17 _ r d

lemma key19 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 19)=atPoint U V Pencil.k := atom19 _ r d

lemma key23 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 23)=atPoint U V Pencil.nt := atom23 _ r d

lemma key29 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 29)=atPoint U V Pencil.h := atom29 _ r d

lemma key31 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 31)=atPoint U V Pencil.j := atom31 _ r d

lemma key37 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 37)=ratio U V 4 := atom37 _ r d

lemma key41 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 41)=ratio U V 5 := atom41 _ r d

lemma key43 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 43)=atPoint U V Pencil.z := atom43 _ r d

lemma key47 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 47)=ratio U V 6 := atom47 _ r d

lemma key53 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 53)=column U V (B U V 3) .first := atom53 _ r d

lemma key59 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 59)=column U V (B U V 3) .second := atom59 _ r d

lemma key61 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 61)=column U V (B U V 4) .first := atom61 _ r d

lemma key67 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 67)=column U V (B U V 4) .second := atom67 _ r d

lemma key71 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 71)=column U V (B U V 5) .first := atom71 _ r d

lemma key73 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 73)=column U V (B U V 5) .second := atom73 _ r d

lemma key79 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 79)=column U V (B U V 6) .first := atom79 _ r d

lemma key83 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 83)=column U V (B U V 6) .second := atom83 _ r d

lemma key89 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 89)=column U V (mixed U V 0) .first := atom89 _ r d

lemma key97 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 97)=column U V (mixed U V 0) .second := atom97 _ r d

lemma key101 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 101)=column U V (mixed U V 1) .first := atom101 _ r d

lemma key103 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 103)=column U V (mixed U V 1) .second := atom103 _ r d

lemma key107 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 107)=column U V (mixed U V 2) .first := atom107 _ r d

lemma key109 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 109)=column U V (mixed U V 2) .second := atom109 _ r d

lemma key113 (r d : ℝ) :
    val (edge (code U V a p w) r d) (atom 113)=column U V (mixed U V 2) .third := atom113 _ r d

end LineBridge
