module

public import LineRibbon.Step

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


variable {E : Env} {p : Plan} {q : Tape} {s : Data} {x : Positions}
  {n k : ℕ} {c i : Slot} {q₀ : Blocks} {J : ℕ→Expr}

lemma on_triple (h : Rows E p s) (w : Law s x)
    (z : (endpoint p n).ok=true) (r d : ℝ) {a b c : ℕ} (k : a+b+c=n+3) :
    let q:=(endpoint p n).block
    val (edge E r d) (volume (q .first a) (q .second b) (q .third c)) =
      volume (x .first a) (x .second b) (x .third c) := by
  obtain ⟨g,g'⟩:=matching h w z
  have old (j : Slot) (l : ℕ) (p₀ : l≤n+1) :
      (fun i=>val (edge E r d) ((endpoint p n).block j l i))=x j l :=
    funext fun i=>g _ _ p₀ i r d
  dsimp only
  rw [eval_volume]
  by_cases m : b=0
  · subst b
    rw [old .second 0 (by omega),w.start]
    exact (zero_mid _ _).trans (zero_mid _ _).symm
  by_cases v : c=0
  · subst c
    rw [old .third 0 (by omega),w.start]
    exact (zero_right _ _).trans (zero_right _ _).symm
  rw [old .first a (by omega)]
  by_cases t : b≤n+1
  · rw [old _ b t]
    rcases show c≤n+1 ∨ c=n+2 by omega with e|e
    · rw [old _ _ e]
    rw [e,funext (fun i=>g' i r d)]
  have r₀ : a=0:=by omega
  have r₁ : c=1:=by omega
  rw [r₀,r₁,old .third 1 (by omega),w.start,w.speed]
  exact (base_repeat _).trans (base_repeat _).symm

theorem volume_zero (h : Rows E p s) (w : Law s x)
    (z : (endpoint p n).ok=true) (r d : ℝ) :
    val (edge E r d) (volumeRow p n)=0 := by
  rw [volumeRow,LineJet.measure,eval_sum,←w.planar (n+3),count]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [mem_range] at ha
  rw [eval_sum]
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [mem_range] at hb
  exact on_triple h w z r d (by omega)

end

end LineRibbon
