module

public import LineEven.Lift

@[expose] public section
namespace LineEven
noncomputable section
open scoped Matrix Classical
open LineChart LineGuard LineLanes
open LineAtlas (Pair exists_pair entry mono)

variable {A : ValuationSubring ℝ} [CharP (FieldAt A) 31] {x y : ℝ} {G : Frame}

lemma corner (p : Pair A x) (q : Pair A y) (d : p.b=1)
    (h : solves (entry p q 15 12) cases31) : False := by
  have a:=vanish h (j:=0) (by decide)
  have b:=vanish h (j:=192) (by decide)
  norm_num [entry,mono,d] at a b
  rcases q.full with e|e <;> tauto

/-- Two separate interpolations keep a possible pole of the multiplier.
The integral direction has denominator one. -/
theorem no_common (h : Near A G) (d : G.v=G.u+2)
    (g : G.Good x y) (e : x∈A)
    (a : LineArea.test g.pivot 8=0) (b : LineArea.test g.pivot 9=0)
    (c : LineArea.test g.pivot 10=0) : False := by
  obtain ⟨t,r⟩:=Over.iff.mpr e
  let p : Pair A x:=⟨1,t,1,by simpa only [one_mul] using r,.one,.inr one_ne_zero⟩
  obtain ⟨q⟩:=exists_pair A y
  have P:=Frame.paired d
  apply corner p q rfl
  intro u k
  simp only [cases31,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with rfl|rfl|rfl
  · exact columns_zero P h check8 g p q a
  · exact columns_zero P h check9 g p q b
  exact columns_zero P h check10 g p q c

theorem impossible (h : Near A G) (d : G.v=G.u+2) (e : x∈A) : ¬G.Pivot x := by
  rintro ⟨_,g,j⟩
  exact no_common h d g e (j 8) (j 9) (j 10)

end

end LineEven
