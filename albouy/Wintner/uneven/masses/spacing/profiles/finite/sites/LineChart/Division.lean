module

public import LineChart.Power

@[expose] public section
namespace LineChart
noncomputable section
open scoped Matrix Classical
open Four LineGuard LineBasis LineArea Finset


open Polynomial

lemma remove_root {p : ℝ[X]} {x : ℝ} {n : ℕ} (h : p.natDegree≤n+1)
    (v : p.eval x=0) : ∃ q : ℝ[X], q.natDegree≤n ∧ ∀ t,p.eval t=(t-x)*q.eval t := by
  obtain ⟨q,e⟩:=dvd_iff_isRoot.mpr (show p.IsRoot x from v)
  refine ⟨q,?_,fun t=>by rw [e,eval_mul,eval_sub,eval_X,eval_C]⟩
  by_cases j : q=0
  · simp [j]
  rw [e,natDegree_mul (X_sub_C_ne_zero x) j,natDegree_X_sub_C] at h
  omega

lemma three_roots {p : ℝ[X]} {n : ℕ} {b d : ℝ} (l : 0<b) (k : b<d)
    (h : p.natDegree≤n+3) (u : p.eval 0=0) (v : p.eval b=0) (w : p.eval d=0) :
    ∃ q : ℝ[X], q.natDegree≤n ∧ ∀ t,p.eval t=t*(t-b)*(t-d)*q.eval t := by
  obtain ⟨p₁,h₁,r₁⟩:=remove_root (n:=n+2) h u
  rw [r₁,sub_zero] at v w
  obtain ⟨p₂,h₂,r₂⟩:=remove_root (n:=n+1) h₁ ((mul_eq_zero.mp v).resolve_left l.ne')
  rw [r₂] at w
  obtain ⟨q,hq,rq⟩:=remove_root (n:=n) h₂
    ((mul_eq_zero.mp ((mul_eq_zero.mp w).resolve_left (l.trans k).ne')).resolve_left
      (sub_ne_zero.mpr k.ne'))
  exact ⟨q,hq,fun t=>by rw [r₁,r₂,rq];ring⟩

namespace Frame
variable (F : Frame)

lemma divide {n : ℕ} (e : 0<n) :
    ∃ q : Polynomial ℝ, q.natDegree≤n-1 ∧
      ∀ x : ℝ, F.edgeOut x n 0 = F.D x*q.eval x := by
  let a : Axis ℝ:=⟨id,2⟩
  obtain ⟨p,d,r⟩:=F.small_out (Small.linear a) (show 0<n+0 from e)
  change ∀ x:ℝ,p.eval x=F.edgeOut x n 0 at r
  obtain ⟨q,h,v⟩:=three_roots (p:=p) (n:=n-1) F.bit_positive F.bit_lt (by omega)
    (by rw [r,(F.roots n).1]) (by rw [r,(F.roots n).2.1]) (by rw [r,(F.roots n).2.2])
  exact ⟨q,h,fun x=>(r x).symm.trans (v x)⟩

variable {ι : Type} {a : Axis ι} {t : ι → ℝ}

lemma small_quotient (h : Small a 1 t) (d : ∀ i,F.D (t i)≠0) {n : ℕ} (l : 0<n) :
    Small a (n-1) (fun i=>F.quotient (t i) n) := by
  obtain ⟨q,m,r⟩:=F.divide l
  obtain ⟨p,k,e⟩:=h
  refine ⟨q.comp p,?_,fun i=>?_⟩
  · rw [natDegree_comp]
    exact (Nat.mul_le_mul m k).trans (by simp)
  change (q.comp p).eval (a.atPt i)=F.quotient (t i) n
  rw [eval_comp,e,quotient,r]
  exact ((mul_div_cancel_left₀ _ (d i))).symm

lemma small_c (h : Small a 1 t) (d : ∀ i,F.D (t i)≠0) :
    Small a 1 (fun i=>F.c (t i)) := by
  simpa only [neg_one_mul,c,show (2:ℕ)-1=1 by decide] using (F.small_quotient h d (n:=2) (by decide)).scale (-1)

end Frame

end

end LineChart
