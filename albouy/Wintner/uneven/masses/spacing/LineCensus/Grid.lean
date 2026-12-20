module

public import LineCensus.Range

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

open Beam
variable {m X : Four.Label→ℝ} {G a b c d e f : ℝ}

/-- Three consecutive gaps chosen from the same finite set. -/
def accepted (m : Four.Label→ℝ) (S : Finset ℝ) :=
  (S ×ˢ S ×ˢ S).filter (fun t=>OptionAt m t.1 t.2.1 t.2.2)

lemma member {S : Finset ℝ} :
    (a,b,c)∈accepted m S ↔ a∈S ∧ b∈S ∧ c∈S ∧ OptionAt m a b c := by
  simp only [accepted,Finset.mem_product,Finset.mem_filter,and_assoc]

/-- A palindromic mass order attains the universal bound. -/
theorem full (p : ∀ i,0<m i) (w : PairedOrder m) (S : Finset ℝ) (h : ∀ x∈S,0<x) :
    (accepted m S).card=S.card^2 := by
  rw [sq,←Finset.card_product]
  refine Finset.card_bij (fun x _=>(x.1,x.2.1)) ?_ ?_ ?_
  · rintro ⟨x,y,z⟩ e
    obtain ⟨r,s,-⟩:=member.mp e
    exact Finset.mem_product.mpr ⟨r,s⟩
  · rintro ⟨x,y,z⟩ r ⟨u,v,w⟩ s e
    change (x,y)=(u,v) at e
    obtain ⟨rfl,rfl⟩:=Prod.mk.inj e
    rw [last_gap p (member.mp r).2.2.2 (member.mp s).2.2.2]
  rintro ⟨a,b⟩ e
  obtain ⟨r,s⟩:=Finset.mem_product.mp e
  exact ⟨(a,b,a),member.mpr ⟨r,s,r,(all_gaps p w).mpr ⟨h _ r,h _ s,rfl⟩⟩,rfl⟩

/-- All other mass orders leave at most one pattern up to scale. -/
theorem sparse (p : ∀ i,0<m i) (w : ¬PairedOrder m) (S : Finset ℝ) :
    (accepted m S).card≤S.card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · rintro ⟨a,b,c⟩ e
    exact (member.mp e).1
  rintro ⟨a,b,c⟩ r ⟨d,e,f⟩ s u
  change a=d at u
  subst d
  have x:=(member.mp r).2.2.2
  obtain ⟨t,_,l,h,k⟩:=x.proportional p w (member.mp s).2.2.2
  have o : t=1:=mul_right_cancel₀ x.positive.1.ne' (l.symm.trans (one_mul a).symm)
  rw [h,k,o,one_mul,one_mul]

theorem exact_grid (p : ∀ i,0<m i) (S : Finset ℝ) (h : ∀ x∈S,0<x) (z : 1<S.card) :
    (accepted m S).card ≤ S.card^2 ∧
      ((accepted m S).card=S.card^2 ↔ PairedOrder m) ∧
      ((accepted m S).card≤S.card ↔ ¬PairedOrder m) := by
  have a:S.card<S.card^2:=by nlinarith
  by_cases w : PairedOrder m
  · rw [full p w S h]
    simp [w,a.not_ge]
  have k:=sparse p w S
  exact ⟨k.trans a.le,iff_of_false (k.trans_lt a).ne w,iff_of_true k w⟩

end LineCensus
