module

public import LineBox.Signs

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

namespace Slim
set_option exponentiation.threshold 550

lemma castDen : (den:ℤ)=unit := by unfold den unit; norm_num

lemma lifted {a b c d : ℕ} (hd : (d:ℤ)≠0)
    (h : 0<(a*b+c*(c+d)-c*(a+b))/d) :
    ((↑((a*b+c*(c+d)-c*(a+b))/d):ℤ)-c) = ((↑a-c)*(↑b-c))/(d:ℤ) := by
  have e : c*(a+b) ≤ a*b+c*(c+d) := by
    by_contra! ne
    rw [Nat.sub_eq_zero_of_le ne.le,Nat.zero_div] at h
    exact lt_irrefl _ h
  rw [Int.natCast_ediv,Int.natCast_sub e]
  simp only [Int.natCast_mul,Int.natCast_add]
  rw [show (a:ℤ)*b+c*(↑c+(d:ℤ))-c*(↑a+(b:ℤ)) =
       ((a:ℤ)-c)*((b:ℤ)-c)+d*c by ring,Int.add_mul_ediv_left _ _ hd]
  exact add_sub_cancel_right ..

lemma cast_gap (p : Slim) : (p.gap:ℤ)= |(p.v:ℤ)-M| := by
  unfold gap
  rcases le_total p.v M with h|h
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

lemma times {p q : Slim} {x y : ℝ} (a : Binds p x) (b : Binds q y) :
    Binds (p*q) (x*y) := by
  change Binds (raw p q) (x*y)
  apply bind
  intro h
  obtain ⟨i,j,s,w⟩:=allowed h
  rw [w,lifted (by rw [castDen];exact positive_unit.ne') s]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_ediv,cast_gap,castDen]
  exact Covers.raw (p:=p.pull) (q:=q.pull) a b (Bool.and_eq_true_iff.mpr ⟨valid i,valid j⟩)

def link : Link Slim ℝ := ⟨Binds,zero,plus,minus,times⟩
end Slim

end LineBox
