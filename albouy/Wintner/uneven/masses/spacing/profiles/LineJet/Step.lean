module

public import LineJet.Basic

@[expose] public section
noncomputable section
namespace LineJet
open scoped Matrix Classical

open Expr Finset
variable {E : Env} {p : Plan} {q : Tape} {s : Data} {x : Positions}
  {n k : ℕ} {c i : Slot} {q₀ : Blocks} {J : ℕ→Expr}

lemma accurate_links (h : Seeds E p s) (u : Accurate E q s x n) :
    EncodesFactors E (links p q n) s x (n+1) := by
  intro k hk r d
  rcases Nat.eq_or_lt_of_le hk with rfl|lt
  · rw [links,pushAt,ite_eq_right (by omega),inv,eval_sum,factorAt]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have m : j≤n:=by simpa using mem_range.mp hj
    rw [eval_mul,eval_weight,eval_mul,eval_radius h u.body (Nat.succ_le_succ m),
      u.edge _ (Nat.sub_le _ _)]
  have l : k≤n:=Nat.lt_succ_iff.mp lt
  rw [links,pushAt,ite_eq_left l]
  exact u.edge _ l r d

lemma eval_raw (g : Encodes E q₀ x n) (h : EncodesFactors E J s x n) (c : Slot) (r d : ℝ) :
    val (edge E r d) (raw q₀ J n c)=loadTerm s x n c r d := by
  rw [raw,eval_sum,loadTerm]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have l : k≤n:=by simpa using mem_range.mp hk
  rw [eval_mul,h _ l,eval_line (g c _ (Nat.sub_le _ _))]

lemma eval_update (h : Seeds E p s) (w : Law s x) (g : Encodes E q₀ x n)
    (pos : 0<n) {v : Expr} (valid : covers v=true)
    (e : ∀ r d, val (edge E r d) v=loadTerm s x n c r d) (i : Slot) :
    Pure E (update p q₀ v n c i) (x c (n+1) i) := by
  intro r d
  have a : (fun u z=>val (edge E u z) v)=loadTerm s x n c:=funext fun u=>funext (e u)
  rw [w.step _ _ _ pos,update,eval_mul,eval_mul,eval_gain,h.a r d,eval_add,
    observation (h.obs i) r d valid,a,eval_mul,eval_mul,eval_drift _ pos,
    h.rate r d,g c n le_rfl i r d]

lemma step (h : Seeds E p s) (w : Law s x) (g : Accurate E q s x n)
    (z : (advance p q n).ok=true) : Accurate E (advance p q n) s x (n+1) := by
  have a:=accurate_links h g
  have b : ∀ c, covers (raw q.block (links p q n) (n+1) c)=true := by
    simp only [advance,legal,Bool.and_eq_true] at z
    rintro (_|_|_)
    · exact z.2.1.1
    · exact z.2.1.2
    exact z.2.2
  refine ⟨?_,a⟩
  intro c j hj i
  by_cases d : j≤n+1
  · simp only [advance,pushAt,ite_eq_left d]
    exact g.body c j d i
  have v : j=n+1+1:=by omega
  subst j
  simp only [advance,pushAt,ite_eq_right (Nat.not_succ_le_self _)]
  exact eval_update h w g.body (by omega) (b c) (eval_raw g.body a c) i

lemma accurate (h : Seeds E p s) (w : Law s x) (z : (run p n).ok=true) :
    Accurate E (run p n) s x n := by
  induction n with
  | zero => exact first_match h w
  | succ n ih =>
    exact step h w (ih ((Bool.and_eq_true _ _).mp z).1) z

end LineJet
