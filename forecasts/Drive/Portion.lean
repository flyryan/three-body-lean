module

public import Drive.Grid
public import Drive.Stable
public import Drive.Cross

@[expose] public section
noncomputable section
namespace Drive
open Set Filter Real
open scoped Topology RealInnerProductSpace
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Tidal.Passage
open ThreeBody.Space.Tidal.Scattering ThreeBody.Space.Burrau
open ThreeBody.Release
open Seven (masses)
open Ephem
variable {M : Masses} {Q V P Z : Triple3} {f : ℝ → Triple3} {D : Set ℝ}
  {a b c d e k s t T u v l h r p q x y σ ε θ θ₀ : ℝ} {i j : ℕ}

lemma duration (hi:i<2158) :
    Icc (boundary i) (boundary (i+1))⊆Icc (72:ℝ) 1001:= by
  refine Icc_subset_Icc ?_ ?_
  · simpa using increasing.monotone (Nat.zero_le i)
  exact (increasing.monotone hi).trans end_time.2.le

lemma short (ht:t∈Icc (boundary i) (boundary (i+1))):
    |delay (target i) t|≤1.8:=by
  have a:=(delay_left i).1
  have b:=delay_right i
  rw [abs_le]
  unfold delay at a b ⊢
  constructor <;> linarith only [a,b,ht.1,ht.2,pi_lt_d20]

lemma split (ht:t∈Icc (72:ℝ) (boundary i)):
    t=72 ∨ ∃ j < i,t∈Icc (boundary j) (boundary (j+1)):=by
  induction i with
  | zero => exact .inl (le_antisymm (ht.2.trans first_time.le) ht.1)
  | succ i ih =>
    by_cases y:t≤boundary i
    · rcases ih ⟨ht.1,y⟩ with a|⟨j,hj,h⟩
      · exact .inl a
      exact .inr ⟨j,Nat.lt_succ_of_lt hj,h⟩
    exact .inr ⟨i,Nat.lt_succ_self i,(lt_of_not_ge y).le,ht.2⟩

lemma covered (ht:t∈Icc (72:ℝ) 1000):
    ∃ j<2158, t∈Icc (boundary j) (boundary (j+1)):=by
  rcases split (i:=2158) ⟨ht.1,ht.2.trans end_time.1.le⟩ with rfl|q
  · exact ⟨0,by decide,first_time.le,first_time.symm.le.trans (increasing.monotone (by decide))⟩
  exact q

lemma Span.portion (h:Span f) (hi:i<2158) :
    ∃ t, Passage (signal f (signAt i)) (boundary i) (boundary (i+1)) t:=by
  have d:=duration hi
  have g:=tags h.inputs i
  have w:=increasing (Nat.lt_succ_self i)
  obtain ⟨_,l⟩:=h.compared g (d (left_mem_Icc.mpr w.le))
  obtain ⟨_,r⟩:=h.compared g (d (right_mem_Icc.mpr w.le))
  rw [delay_right] at r
  apply Drive.cross (g:=signal f (signAt i)) _ _ (l.startBound (delay_left _)) (r.endBound ⟨le_rfl,by linarith only [pi_lt_d20]⟩) w
  · exact fun t ht=>((h.along (d ht)).const_mul _).continuousAt.continuousWithinAt
  exact fun t ht=>h.down g (d ht) (short ht)

end Drive
