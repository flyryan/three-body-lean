module

public import Ridge.Step

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


lemma least (Z K : ι → ℝ) (a : ι) : ∃ i, K i=K a ∧ ∀ k,K k=K a → Z i≤Z k := by
  let S := univ.filter (fun i => K i=K a)
  have g (k) : k∈S ↔ K k=K a := by simp [S]
  obtain ⟨i,w,t⟩ := S.exists_min_image Z ⟨a,(g _).mpr rfl⟩
  exact ⟨i,(g _).mp w,fun _ h => t _ ((g _).mpr h)⟩

def Shift (Y Z K : ι → ℝ) (a c : ι) (t : ℝ) :=
  ∀ ⦃i j⦄, K i=K a → K j=K c → Y i≠Y j → Z i≠Z j → Z j-Z i=t

omit [Fintype ι] in
lemma Shift.rev {t} (q : Shift Y Z K a c t) : Shift Y Z K c a (-t) := by
  intro i j l g n e
  rw [←q g l n.symm e.symm]
  ring

omit [Fintype ι] in
lemma Two.minimum (T : Two Y Z (layer X Z r) a b c d) (f : Chart X Y Z)
    (z : ∀ k,Y k≠0)
    (l : layer X Z r u=layer X Z r a) (g : layer X Z r v=layer X Z r c)
    (L : ∀ k,layer X Z r k=layer X Z r a → Z u≤Z k)
    (R : ∀ k,layer X Z r k=layer X Z r c → Z v≤Z k) :
    Shift Y Z (layer X Z r) a c (Z v-Z u) := by
  intro i j w p n e
  obtain ⟨x,h,jx⟩ := T.reach f z w p n e l
  obtain ⟨y,d,iy⟩ := T.flip.reach f z p w n.symm e.symm g
  linarith [L _ d,R _ h]

end Ridge
