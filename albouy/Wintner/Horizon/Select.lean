module

public import Horizon.Labels

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

lemma opposite_lines {C : Clock} {a b c d : ℝ} (e : line C a b= -line C c d) :
    a= -c ∧ b= -d := by
  refine same_lines (C:=C) (e.trans ?_)
  rw [line,line,map_neg,map_neg];ring

lemma negative_pair {C : Clock} {a b : ℝ} (e : C.embed a= -C.embed b) : a= -b :=
  C.embed.injective (by rw [map_neg];exact e)

theorem Marks.select (h : Marks m u x y z k) : ∃ σ e, Pattern m x y z σ e := by
  obtain ⟨C,_⟩ := Clock.exists_at 0
  rcases h.image C with
    ⟨i,j,l,o,d,a,b,c,r,s⟩|⟨i,j,l,o,d,a,b,r,s,c,v⟩
  · obtain ⟨p,t⟩ := same_lines c
    refine ⟨Equiv.swap i j,false,⟨i,j,l,o,d,.inl ⟨rfl,rfl⟩⟩,swap_same (C.embed.injective a),?_,?_,?_⟩
    · simpa only [polarity,Bool.false_eq_true,ite_false,one_mul] using swap_same p
    · simpa only [polarity,Bool.false_eq_true,ite_false,neg_mul,one_mul] using
        swap_neg d (negative_pair b)
          ((map_eq_zero_iff C.embed C.embed.injective).mp r)
          ((map_eq_zero_iff C.embed C.embed.injective).mp s)
    simpa only [polarity,Bool.false_eq_true,ite_false,one_mul] using swap_same t
  obtain ⟨p,t⟩ := opposite_lines c
  obtain ⟨w,f⟩ := opposite_lines v
  refine ⟨Four.opposite i l j o,true,⟨i,j,l,o,d,.inr ⟨rfl,rfl⟩⟩,
    d.mid.masses (C.embed.injective a) (C.embed.injective b),?_,?_,?_⟩
  · simpa only [polarity,ite_true,neg_mul,one_mul] using four_neg d p w
  · simpa only [polarity,ite_true,neg_neg,one_mul] using d.mid.masses
      (C.embed.injective r) (C.embed.injective s)
  simpa only [polarity,ite_true,neg_mul,one_mul] using four_neg d t f

end Horizon
