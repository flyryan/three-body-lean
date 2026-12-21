module

public import LineBridge.Code

@[expose] public section
noncomputable section
namespace LineBridge
open scoped Matrix Classical

open Four LinePencil LineSign
open LineSign.Pencil (atPoint)
variable {U V : ℝ}

open LineJet LineJet.Expr
variable {a p w : ℝ}

lemma input1 (g : Site U V) (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 1 i)=see U V i (study (code U V a p w) 1) := by
  change _=see U V i (study (code U V a p w) (2^0))
  rw [study_b,reading_origin g]
  cases i <;> norm_num only [Pattern.table,triple,eval_nat,eval_neg,key13]

lemma input2 (g : Site U V) (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 2 i)=see U V i (study (code U V a p w) 2) := by
  change _=see U V i (study (code U V a p w) (2^1))
  rw [study_b,reading_one g]
  cases i <;> norm_num only [Pattern.table,triple,eval_nat,eval_neg,key43,key17]

lemma input4 (g : Site U V) (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 4 i)=see U V i (study (code U V a p w) 4) := by
  change _=see U V i (study (code U V a p w) (2^2))
  rw [study_b,reading_two g]
  cases i <;> norm_num only [Pattern.table,triple,eval_nat,eval_neg,key23,key29]

lemma input8 (g : Site U V) (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 8 i)=see U V i (study (code U V a p w) 8) := by
  change _=see U V i (study (code U V a p w) (2^3))
  rw [study_b]
  cases i <;> norm_num only [Pattern.table,triple,eval_nat,eval_neg,key53,key59]
  exact (reading_three g).symm

lemma input16 (g : Site U V) (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 16 i)=see U V i (study (code U V a p w) 16) := by
  change _=see U V i (study (code U V a p w) (2^4))
  rw [study_b]
  cases i <;> norm_num only [Pattern.table,triple,eval_neg,key61,key67,key37]
  exact (reading_high g (b:=4) (by decide)).symm

lemma input32 (g : Site U V) (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 32 i)=see U V i (study (code U V a p w) 32) := by
  change _=see U V i (study (code U V a p w) (2^5))
  rw [study_b]
  cases i <;> norm_num only [Pattern.table,triple,eval_neg,key71,key73,key41]
  exact (reading_high g (b:=5) (by decide)).symm

lemma input64 (g : Site U V) (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 64 i)=see U V i (study (code U V a p w) 64) := by
  change _=see U V i (study (code U V a p w) (2^6))
  rw [study_b]
  cases i <;> norm_num only [Pattern.table,triple,eval_neg,key79,key83,key47]
  exact (reading_high g (b:=6) (by decide)).symm

lemma input3 (g : Site U V) (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 3 i)=see U V i (study (code U V a p w) 3) := by
  change _=see U V i (study (code U V a p w) (2^0*3))
  rw [study_m]
  cases i <;> norm_num only [Pattern.table,triple,eval_neg,key89,key97,key19]
  exact (last_zero g).symm

lemma input6 (g : Site U V) (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 6 i)=see U V i (study (code U V a p w) 6) := by
  change _=see U V i (study (code U V a p w) (2^1*3))
  rw [study_m]
  cases i <;> norm_num only [Pattern.table,triple,eval_neg,key101,key103,key31]
  exact (last_one g).symm

lemma input12 (i : Slot) (r d : ℝ) :
    val (edge (code U V a p w) r d) (Pattern.table 12 i)=see U V i (study (code U V a p w) 12) := by
  change _=see U V i (study (code U V a p w) (2^2*3))
  rw [study_m]
  cases i <;> norm_num only [Pattern.table,triple,key107,key109,key113]

lemma known (g : Site U V) (i : Slot) : Known (code U V a p w) (see U V i) (fun n=>Pattern.table n i) := by
  intro n hn
  simp only [LineJet.accepts,Bool.or_eq_true,beq_iff_eq,or_assoc] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact input1 g i
  · exact input2 g i
  · exact input4 g i
  · exact input8 g i
  · exact input16 g i
  · exact input32 g i
  · exact input64 g i
  · exact input3 g i
  · exact input6 g i
  · exact input12 i

end LineBridge
