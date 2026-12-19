module

public import Crown.Inner

@[expose] public section
noncomputable section
namespace Crown
open Set Filter Topology Polynomial

open Finset Ridge
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K m : ι → ℝ} {s r t w : ℝ} {a b c d i j k : ι}
local notation "L" => layer X Z r


variable {F : ℝ→ℝ→ℝ→ℝ}

theorem Test.all (h : Test X Y Z m F) (c : Chart X Y Z) (p : Peak X Y Z r s)
    (y : Y a=0) (o : ι) : matched X Y Z m o := by
  by_contra w
  let D := univ.filter (fun i=>¬matched X Y Z m i)
  have e (i) : i∈D ↔ ¬matched X Y Z m i := by simp [D]
  obtain ⟨i,z,max⟩ := D.exists_max_image (fun i=>|Y i|) ⟨o,(e o).mpr w⟩
  have q := (e i).mp z
  have u : Y i≠0 := fun y=>q ⟨i,origin y⟩
  obtain ⟨b,d,v,x,k,g,t⟩ := place h c p y u q
  have n : Y b≠Y i := by
    intro r
    rw [r] at g
    exact (mul_self_pos.mpr u).not_ge g
  let f := |Z b-Z i|/|Y b-Y i|
  have m₀ : Hit X Y Z r f b i := by
    have j : X b-X i=r*(Z b-Z i) := by unfold layer at x;linarith
    exact ⟨n,k,j,(hit (X:=X) n k).rate⟩
  apply q
  refine h.sole c v (h.seen c v m₀ u) ?_
  intro j l v'
  have d' : L d=L i := by rw [layer,v.east,v.same];exact x
  have l' : L j=L i := v'.elim
    (fun a=>a.constant.symm.trans x) (fun a=>a.constant.symm.trans d')
  have b' := t j l' l
  have f' : X j=X i := by unfold layer at l';rw [b'] at l';linarith
  have t' : |Y j|=|Y i| := by
    have m := max j ((e j).mpr l)
    rcases v' with f|f
    · exact distance g m (radius_eq m₀ f rfl b').symm
    have r := radius_eq m₀ f v.same b'
    rw [v.north,show -Y b-Y j= -(Y b- -Y j) by ring,abs_neg] at r
    simpa using distance g (c:=-Y j) (by rwa [abs_neg]) (by simpa using r.symm)
  rcases abs_eq_abs.mp t' with a|a
  · exact .inl (c.unique _ _ f' a)
  exact .inr ⟨f',a,b'⟩

end Crown
