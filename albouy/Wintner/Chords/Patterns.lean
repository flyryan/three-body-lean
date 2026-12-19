module

public import Chords.Allowed

/-! Building a reference configuration from the mass constraints. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


def Supports (m : ι→ℝ) : Prop := ∃ a b c x y,Design m x y a b c

theorem Pairs.supports (p : Pairs m) : Supports m := by
  classical
  obtain ⟨a,b,c,d,n,ac,bd,z⟩ := p
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,not_or,and_true,not_false_eq_true] at n
  obtain ⟨⟨ab,ac',ad⟩,⟨bc,bd'⟩,cd⟩ := n
  let x := fun i => if a=i then (1:ℝ) else if b=i then 0 else if c=i then 0 else
    if d=i then 1 else 1/2
  let y := fun i => if a=i then (0:ℝ) else if b=i then 0 else if c=i then 1 else
    if d=i then 1 else 1/2
  have h : Square m x y a b c d := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,ac,bd,?_⟩
    · simp [x]
    · simp [y]
    · simp [x,ab]
    · simp [y,ab]
    · simp [x,ac',bc]
    · simp [y,ac',bc]
    · simp [x,ad,bd',cd]
    · simp [y,ad,bd',cd]
    intro i
    by_cases ha : a=i
    · exact .inl ha.symm
    right
    by_cases hb : b=i
    · exact .inl hb.symm
    right
    by_cases hc : c=i
    · exact .inl hc.symm
    right
    by_cases hd : d=i
    · exact .inl hd.symm
    right
    simp [x,y,ha,hb,hc,hd]
  exact ⟨a,b,c,x,y,h.injective z,.inl ⟨d,h⟩⟩

theorem Six.supports (p : Six m) : Supports m := by
  classical
  obtain ⟨a,b,c,d,e,f,o,n,mb,mc,md,me,mf,mo,labels⟩ := p
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,not_or,and_true,not_false_eq_true] at n
  obtain ⟨⟨ab,ac,ad,ae,af,ao⟩,⟨bc,bd,be,bf,bo⟩,⟨cd,ce,cf,co⟩,⟨de,df,dO⟩,⟨ef,eo⟩,fo⟩ := n
  let x := fun i => if a=i then (1:ℝ) else if b=i then 0 else if c=i then 0 else
    if d=i then 2 else if e=i then 1 else if f=i then 2 else 1
  let y := fun i => if a=i then (0:ℝ) else if b=i then 0 else if c=i then 1 else
    if d=i then 1 else if e=i then 2 else if f=i then 2 else 1
  have h : Crown m x y a b c d e f o := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,mb,mc,md,me,mf,mo,labels⟩
    · simp [x]
    · simp [y]
    · simp [x,ab]
    · simp [y,ab]
    · simp [x,ac,bc]
    · simp [y,ac,bc]
    · simp [x,ad,bd,cd]
    · simp [y,ad,bd,cd]
    · simp [x,ae,be,ce,de]
    · simp [y,ae,be,ce,de]
    · simp [x,af,bf,cf,df,ef]
    · simp [y,af,bf,cf,df,ef]
    · simp [x,ao,bo,co,dO,eo,fo]
    · simp [y,ao,bo,co,dO,eo,fo]
  exact ⟨a,b,c,x,y,h.injective,.inr ⟨d,e,f,o,h⟩⟩

theorem supports_iff : Supports m ↔ Pairs m ∨ Six m := by
  constructor
  · rintro ⟨_,_,_,_,_,h⟩
    exact h.allowed
  exact fun h => h.elim Pairs.supports Six.supports

end Chords
