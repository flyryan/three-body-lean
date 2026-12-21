module

public import LineSpan.Mixed

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr


open Finset
variable {E : Env} {p : Plan} {q : Tape} {s : Data} {x : Positions}
  {n k : ℕ} {c i : Slot} {q₀ : Blocks} {J : ℕ→Expr}

structure Ready (E : Env) (p : Plan) (s : Data) : Prop extends Seeds E p s where
  full : ∀ i,Supplied E (s.obs i) (fun k=>p.map k i)

def good (q : Tape) (p : Plan) (n : ℕ) : Bool :=
  let v:=raw q.block (links p q n) (n+1)
  safe (v .first) && safe (v .second) && safe (v .third)

def seen (p : Plan) : ℕ→Bool
  | 0 => true
  | n+1 => seen p n && good (run p n) p n

def usable (p : Plan) (n : ℕ) := seen p n && safe (endPull (run p n) n)

lemma eval_wide (h : Ready E p s) (w : Law s x) (g : Encodes E q₀ x n)
    (pos : 0<n) {v : Expr} (valid : safe v=true)
    (e : ∀ r d, val (edge E r d) v=loadTerm s x n c r d) (i : Slot) :
    Pure E (update p q₀ v n c i) (x c (n+1) i) := by
  intro r d
  have a : (fun u z=>val (edge E u z) v)=loadTerm s x n c:=funext fun u=>funext (e u)
  rw [w.step _ _ _ pos,update,eval_mul,eval_mul,eval_gain,h.a r d,eval_add,
    applied (h.full i) r d valid,a,eval_mul,eval_mul,eval_drift _ pos,
    h.rate r d,g c n le_rfl i r d]

lemma forward (h : Ready E p s) (w : Law s x) (g : Accurate E q s x n)
    (z : good q p n=true) : Accurate E (advance p q n) s x (n+1) := by
  have a:=accurate_links h.toSeeds g
  have b : ∀ c, safe (raw q.block (links p q n) (n+1) c)=true := by
    simp only [good,Bool.and_eq_true] at z
    rintro (_|_|_)
    · exact z.1.1
    · exact z.1.2
    exact z.2
  refine ⟨?_,a⟩
  intro c j hj i
  by_cases d : j≤n+1
  · simp only [advance,pushAt,ite_eq_left d]
    exact g.body c j d i
  have v : j=n+1+1:=by omega
  subst j
  simp only [advance,pushAt,ite_eq_right (Nat.not_succ_le_self _)]
  exact eval_wide h w g.body (by omega) (b c) (eval_raw g.body a c) i

lemma right (h : Ready E p s) (w : Law s x) (z : seen p n=true) :
    Accurate E (run p n) s x n := by
  induction n with
  | zero => exact first_match h.toSeeds w
  | succ n ih =>
    exact forward h w (ih ((Bool.and_eq_true _ _).mp (show seen p n && good (run p n) p n=true from z)).1) ((Bool.and_eq_true _ _).mp z).2

lemma complete (h : Ready E p s) (w : Law s x)
    (z : usable p n=true) :
    Encodes E (target p n).block x (n+1) ∧
    (∀ i,Pure E ((target p n).block .third (n+2) i) (x .third (n+2) i)) := by
  simp only [usable,Bool.and_eq_true] at z
  have g:=right h w z.1
  constructor
  · intro c j a i
    simp only [target,finish,pushAt,ite_eq_left a]
    exact g.body _ _ a _
  intro i
  simp only [target,finish,pushAt,ite_eq_right (Nat.not_succ_le_self _),ite_true]
  exact eval_wide h w g.body (Nat.succ_pos _) z.2 (last_edge w g) i

lemma exact_at (h : Ready E p s) (w : Law s x)
    (z : usable p n=true) (r d : ℝ) {a b c : ℕ} (k : a+b+c=n+3) :
    let q:=(target p n).block
    val (edge E r d) (volume (q .first a) (q .second b) (q .third c)) =
      volume (x .first a) (x .second b) (x .third c) := by
  obtain ⟨g,g'⟩:=complete h w z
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

theorem zero_row (h : Ready E p s) (w : Law s x)
    (z : usable p n=true) (r d : ℝ) :
    val (edge E r d) (row p n)=0 := by
  rw [row,LineJet.measure,eval_sum,←w.planar (n+3),count]
  refine Finset.sum_congr rfl ?_
  intro a ha
  rw [mem_range] at ha
  rw [eval_sum]
  refine Finset.sum_congr rfl ?_
  intro b hb
  rw [mem_range] at hb
  exact exact_at h w z r d (by omega)

end LineSpan
