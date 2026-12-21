module

public import LineBasis.Code

@[expose] public section
noncomputable section
namespace LineBasis
open scoped Matrix Classical
open Four LineJet Beam
open LineJet.Expr LineSpan

namespace Axes
variable {A : Axes}

variable {a p w : ℝ}

lemma read_key {k b d : ℕ} (h : k=2^b*3^d) (E : Env) (i : Slot) :
    A.see i (study E k)=A.sample b d i := by
  subst k
  exact study_two A E b d i

lemma input1 (g : A.Fit) (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 1 i)=
    A.see i (study (A.values a p w) 1) := by
  rw [read_key (b:=0) (d:=0) (by decide),g.mass0]
  cases i <;> norm_num only [table,triple,eval_nat,eval_neg,key13]

lemma input2 (g : A.Fit) (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 2 i)=
    A.see i (study (A.values a p w) 2) := by
  rw [read_key (b:=1) (d:=0) (by decide)]
  cases i <;> norm_num only [table,triple,eval_nat,eval_neg,key43,key17,neg_neg,g.mass1]

lemma input4 (g : A.Fit) (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 4 i)=
    A.see i (study (A.values a p w) 4) := by
  rw [read_key (b:=2) (d:=0) (by decide)]
  cases i <;> norm_num only [table,triple,eval_nat,eval_neg,key23,key29,g.mass2]

lemma input8 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 8 i)=
    A.see i (study (A.values a p w) 8) := by
  rw [read_key (b:=3) (d:=0) (by decide)]
  cases i <;> norm_num only [table,triple,key53,key59,key37]

lemma input16 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 16 i)=
    A.see i (study (A.values a p w) 16) := by
  rw [read_key (b:=4) (d:=0) (by decide)]
  cases i <;> norm_num only [table,triple,key61,key67,key41]

lemma input32 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 32 i)=
    A.see i (study (A.values a p w) 32) := by
  rw [read_key (b:=5) (d:=0) (by decide)]
  cases i <;> norm_num only [table,triple,key71,key73,key47]

lemma input64 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 64 i)=
    A.see i (study (A.values a p w) 64) := by
  rw [read_key (b:=6) (d:=0) (by decide)]
  cases i <;> norm_num only [table,triple,key79,key83,key127]

lemma input3 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 3 i)=
    A.see i (study (A.values a p w) 3) := by
  rw [read_key (b:=0) (d:=1) (by decide)]
  cases i <;> norm_num only [table,triple,key89,key97,key19,eval_neg,neg_neg]

lemma input6 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 6 i)=
    A.see i (study (A.values a p w) 6) := by
  rw [read_key (b:=1) (d:=1) (by decide)]
  cases i <;> norm_num only [table,triple,key101,key103,key31]

lemma input12 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 12 i)=
    A.see i (study (A.values a p w) 12) := by
  rw [read_key (b:=2) (d:=1) (by decide)]
  cases i <;> norm_num only [table,triple,key107,key109,key113]

lemma input24 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 24 i)=
    A.see i (study (A.values a p w) 24) := by
  rw [read_key (b:=3) (d:=1) (by decide)]
  cases i <;> norm_num only [table,triple,key131,key137,key139]

lemma input48 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 48 i)=
    A.see i (study (A.values a p w) 48) := by
  rw [read_key (b:=4) (d:=1) (by decide)]
  cases i <;> norm_num only [table,triple,key149,key151,key157]

lemma input9 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 9 i)=
    A.see i (study (A.values a p w) 9) := by
  rw [read_key (b:=0) (d:=2) (by decide)]
  cases i <;> norm_num only [table,triple,key163,key167,key173]

lemma input18 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 18 i)=
    A.see i (study (A.values a p w) 18) := by
  rw [read_key (b:=1) (d:=2) (by decide)]
  cases i <;> norm_num only [table,triple,key179,key181,key191]

lemma input36 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 36 i)=
    A.see i (study (A.values a p w) 36) := by
  rw [read_key (b:=2) (d:=2) (by decide)]
  cases i <;> norm_num only [table,triple,key193,key197,key199]

lemma input27 (i : Slot) (r z : ℝ) :
    val (LineJet.edge (A.values a p w) r z) (table 27 i)=
    A.see i (study (A.values a p w) 27) := by
  rw [read_key (b:=0) (d:=3) (by decide)]
  cases i <;> norm_num only [table,triple,key211,key223,key227]

lemma supplied (g : A.Fit) (i : Slot) :
    Supplied (A.values a p w) (A.see i) (fun n=>table n i) := by
  intro n hn
  simp only [acceptsAll,LineJet.accepts,Bool.or_eq_true,beq_iff_eq,or_assoc] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact input1 g i
  · exact input2 g i
  · exact input4 g i
  · exact input8 i
  · exact input16 i
  · exact input32 i
  · exact input64 i
  · exact input3 i
  · exact input6 i
  · exact input12 i
  · exact input24 i
  · exact input48 i
  · exact input9 i
  · exact input18 i
  · exact input36 i
  · exact input27 i

end Axes

end LineBasis
