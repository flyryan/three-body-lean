module

public import Crown.Live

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

lemma place (h : Test X Y Z m F) (c : Chart X Y Z) (p : Peak X Y Z r s)
    (y : Y a=0) (u : Y i≠0) (q : ¬matched X Y Z m i) :
    ∃ b d,Twin X Y Z m b d ∧ L b=L i ∧ Z b≠Z i ∧ Y b*Y i≤0 ∧
      ∀ k,L k=L i → ¬matched X Y Z m k → Z k=Z i := by
  obtain ⟨j,z,v,w⟩ := anchor c p y u
  have right (k) (e : L k=L i) (n : ¬matched X Y Z m k) : Z k=Z j := by
    by_contra g
    have t : Y k≠0 := fun b=>n ⟨k,origin b⟩
    exact n (h.external c t z (v.trans_eq e.symm) (fun l o r=> (w l o r).trans e.symm) g)
  have r' := right i rfl q
  have all (k) (e : L k=L i) (n : ¬matched X Y Z m k) : Z k=Z i :=
    (right k e n).trans r'.symm
  obtain ⟨l,t,x⟩ := p.chosen
  obtain ⟨b,f,_⟩ := c.seek x i u
  have b' : matched X Y Z m b := by
    by_contra n
    exact f.side (all b f.constant.symm n).symm
  obtain ⟨d,e⟩ := b'
  rcases le_total (Y b*Y i) 0 with l|l
  · exact ⟨b,d,e,f.constant.symm,f.side.symm,l,all⟩
  have same : L d=L b := by rw [layer,layer,e.east,e.same]
  exact ⟨d,b,e.rev,same.trans f.constant.symm,e.same.trans_ne f.side.symm,
    by rw [e.north,neg_mul];exact neg_nonpos.mpr l,all⟩

lemma distance {a b c : ℝ} (g : a*b ≤ 0) (d : |c|≤|b|)
    (e : |a-b|=|a-c|) : |c|=|b| := by
  have f : |a-b|=|a|+|b| := by
    apply (sq_eq_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))).mp
    rw [add_sq,sq_abs,sq_abs,sq_abs,mul_assoc,←abs_mul,abs_of_nonpos g]
    ring
  exact le_antisymm d (le_of_add_le_add_left (f ▸ e.trans_le (abs_sub _ _)))

end Crown
