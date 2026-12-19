module

public import Ridge.Pair

@[expose] public section
noncomputable section
namespace Ridge
open Set Filter Topology Polynomial

open Finset
open scoped Classical
variable {ι : Type} [Fintype ι]
variable {X Y Z K : ι → ℝ} {s r : ℝ} {a b c d i j u v : ι}


omit [Fintype ι] in
lemma Two.ban (T : Two Y Z K a b c d) (f : Chart X Y Z)
    (z : ∀ k,Y k≠0)
    (l : K u=K a) (w : ∀ k,K k=K c → Z u<Z k) {t : ℝ}
    (q : Shift Y Z K a c t) (e : Y i≠Y j) : Z i≠Z j := by
  intro y
  obtain ⟨v,r,p⟩ := f.radial e y u (z u)
  have m : K v=K a := (T.covers v).resolve_right (fun g => (w _ g).ne p)
  have h (k) (g : K k=K c) : Z k - Z u=t := by
    by_cases b : Y u=Y k
    · rw [p]
      exact q m g (fun j => r (b.trans j.symm)) (by rw [←p];exact (w _ g).ne)
    exact q l g b (w _ g).ne
  exact T.second (by linarith [h c rfl,h d T.cd.symm])

def Cross (Y Z K : ι → ℝ) (a c : ι) (t : ℝ) :=
  ∀ ⦃i j⦄, K i=K a → K j=K c → Y i≠Y j → Z j-Z i=t

omit [Fintype ι] in
lemma Cross.rev {t} (q : Cross Y Z K a c t) : Cross Y Z K c a (-t) := by
  intro i j l g n
  rw [←q g l n.symm]
  ring

lemma Two.uniform (T : Two Y Z (layer X Z r) a b c d) (f : Chart X Y Z)
    (z : ∀ k,Y k≠0) : ∃ t,Cross Y Z (layer X Z r) a c t := by
  obtain ⟨u,l,L⟩ := least Z (layer X Z r) a
  obtain ⟨v,g,R⟩ := least Z (layer X Z r) c
  have h := T.minimum f z l g L R
  refine ⟨Z v-Z u,?_⟩
  intro i j A B e
  rcases lt_trichotomy (Z u) (Z v) with n|n|n
  · exact h A B e (T.ban f z l (fun k b => n.trans_le (R k b)) h e)
  · by_cases p : Z i=Z j
    · rw [p,n,sub_self,sub_self]
    exact h A B e p
  exact h A B e (T.flip.ban f z g (fun k b => n.trans_le (L k b)) h.rev e)

end Ridge
