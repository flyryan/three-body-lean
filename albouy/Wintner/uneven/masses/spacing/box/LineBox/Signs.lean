module

public import LineBox.Slim

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

namespace Slim
set_option exponentiation.threshold 550
variable {p q : Slim} {x y : ℝ}

def Binds (p : Slim) (x : ℝ) := Covers (pull p) x

lemma valid (h : 0<p.v) : p.pull.ok=true := by
  exact decide_eq_true h

lemma check {m n : ℕ} (h : Binds ⟨m,n⟩ x) (v : 0<m) :
    |K*x-↑((m:ℤ)-M)| ≤ ↑(n:ℤ) := h (decide_eq_true v)

lemma bind {m n : ℕ} (h : 0<m → |K*x-↑((m:ℤ)-M)| ≤ ↑(n:ℤ)) :
    Binds ⟨m,n⟩ x := fun ok=> h (of_decide_eq_true ok)

lemma fromBall {p : Ball} (h : Covers p x) : Binds (push p) x := by
  apply bind
  split
  next e =>
    intro v
    rw [Int.toNat_of_nonneg (by omega : 0≤(M:ℤ)+p.c),add_comm (M:ℤ) p.c,
      add_sub_cancel_right]
    exact (h e).trans (by exact_mod_cast (Int.self_le_toNat p.r))
  · simp

lemma zero : Binds 0 0 := by
  change Binds ⟨M,0⟩ 0
  apply bind
  intro _
  rw [sub_self]
  simp only [Int.natCast_zero,Int.cast_zero,mul_zero,sub_self,abs_zero,le_refl]

lemma positivePair {m n : ℕ} (h : 0<m*n) : 0<m ∧ 0<n :=
  ⟨Nat.pos_of_ne_zero (fun e=>by rw [e,zero_mul] at h; exact (lt_irrefl _ h)),
   Nat.pos_of_ne_zero (fun e=>by rw [e,mul_zero] at h; exact (lt_irrefl _ h))⟩

lemma allowed {c : ℕ} (v : 0<c*(guard p*guard q)) :
    0<p.v ∧ 0<q.v ∧ 0<c ∧ c*(guard p*guard q)=c := by
  have f : 0<c ∧ 0<guard p*guard q := positivePair v
  have g : 0<guard p ∧ 0<guard q := positivePair f.2
  have i : 0<p.v := by unfold guard at g;omega
  have j : 0<q.v := by unfold guard at g;omega
  refine ⟨i,j,f.1,?_⟩
  rw [show guard p=1 by unfold guard;omega,show guard q=1 by unfold guard;omega,
    mul_one,mul_one]

lemma plus (a : Binds p x) (b : Binds q y) : Binds (p+q) (x+y) := by
  change Binds ⟨(p.v+q.v-M)*(guard p*guard q),p.r+q.r⟩ (x+y)
  apply bind
  intro h
  obtain ⟨i,j,s,w⟩:=allowed h
  have e : ((p.v+q.v-M:ℕ):ℤ)-M=((p.v:ℤ)-M)+(↑q.v-M) := by omega
  rw [w,e,Int.natCast_add]
  exact Covers.add (p:=p.pull) (q:=q.pull) a b (Bool.and_eq_true_iff.mpr ⟨valid i, valid j⟩)

lemma minus (a : Binds p x) (b : Binds q y) : Binds (p-q) (x-y) := by
  change Binds ⟨(M+p.v-q.v)*(guard p*guard q),p.r+q.r⟩ (x-y)
  apply bind
  intro h
  obtain ⟨i,j,s,w⟩:=allowed h
  have e : ((M+p.v-q.v:ℕ):ℤ)-M=((p.v:ℤ)-M)-(↑q.v-M) := by omega
  rw [w,e,Int.natCast_add]
  exact Covers.sub (p:=p.pull) (q:=q.pull) a b (Bool.and_eq_true_iff.mpr ⟨valid i, valid j⟩)
end Slim

end LineBox
