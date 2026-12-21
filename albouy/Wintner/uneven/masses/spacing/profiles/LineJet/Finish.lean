module

public import LineJet.Step

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

open Expr Finset
variable {E : Env} {p : Plan} {q : Tape} {s : Data} {x : Positions}
  {n k : ℕ} {c i : Slot} {q₀ : Blocks} {J : ℕ→Expr}

lemma last_edge (w : Law s x) (g : Accurate E q s x n) (r d : ℝ) :
    val (edge E r d) (endPull q n)=loadTerm s x (n+1) .third r d := by
  rw [endPull,eval_sum,loadTerm,sum_range_succ _ (n+1),Nat.sub_self,w.start]
  have y : lin (basis .third) r d=0:=by simp [lin,basis,triple]
  rw [y,mul_zero,add_zero]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have l : k≤n:=by simpa using mem_range.mp hk
  rw [eval_mul,g.edge _ l,eval_line (g.body _ _ (Nat.sub_le _ _))]

lemma finished (h : Seeds E p s) (w : Law s x)
    (z : (target p n).ok=true) :
    Encodes E (target p n).block x (n+1) ∧
    (∀ i,Pure E ((target p n).block .third (n+2) i) (x .third (n+2) i)) := by
  simp only [target,finish,Bool.and_eq_true] at z
  have g:=accurate h w z.1
  constructor
  · intro c j a i
    simp only [target,finish,pushAt,ite_eq_left a]
    exact g.body _ _ a _
  intro i
  simp only [target,finish,pushAt,ite_eq_right (Nat.not_succ_le_self _),ite_true]
  exact eval_update h w g.body (Nat.succ_pos _) z.2 (last_edge w g) i

lemma eval_volume (E : Env) (a b c : Row Expr) :
    val E (volume a b c)=volume (fun i=>val E (a i)) (fun i=>val E (b i))
      (fun i=>val E (c i)) := by
  simp only [volume,eval_add,eval_sub,eval_mul]

lemma zero_right (a b : Row ℝ) : volume a b (triple 0 0 0)=0 := by
  simp [volume,triple]

lemma zero_mid (a b : Row ℝ) : volume a (triple 0 0 0) b=0 := by
  simp [volume,triple]

lemma base_repeat (a : Row ℝ) : volume (triple 1 0 0) a (triple 1 0 0)=0 := by
  simp [volume,triple]

lemma at_slot (h : Seeds E p s) (w : Law s x)
    (z : (target p n).ok=true) (r d : ℝ) {a b c : ℕ} (k : a+b+c=n+3) :
    let q:=(target p n).block
    val (edge E r d) (volume (q .first a) (q .second b) (q .third c)) =
      volume (x .first a) (x .second b) (x .third c) := by
  obtain ⟨g,g'⟩:=finished h w z
  have old (j : Slot) (l : ℕ) (p₀ : l≤n+1) :
      (fun i=>val (edge E r d) ((target p n).block j l i))=x j l :=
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

theorem vanishes (h : Seeds E p s) (w : Law s x)
    (z : (target p n).ok=true) (r d : ℝ) :
    val (edge E r d) (row p n)=0 := by
  rw [row,measure,eval_sum,←w.planar (n+3),count]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [mem_range] at ha
  rw [eval_sum]
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [mem_range] at hb
  exact at_slot h w z r d (by omega)

end LineJet
