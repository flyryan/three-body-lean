import LiftPair

/-! The signs here refer to the square root in the original radial clock.
Both rational diagrams use d>2, so the conversion to scaled units is positive. -/
namespace Three.PhysicalLift
noncomputable section
open LiftPair

def residue (b m h d θ r : ℝ) := b^2*h^2/r^3 - 2*(m^2-b^2*h^2)/(d^2*r*(r+θ)^2)

lemma convert_root {b m h d k r : ℝ} (hr : r≠0) (a : r+h≠0)
    (hk : k≠0) (e : r^2=d^2) :
    residue b m h d (k*h) (k*r)=2*raw b m h r/k^3 := by
  unfold residue raw
  rw [← e, ← mul_add]
  field_simp

def miss (a b h d : ℝ) (side : ℝ) :=
  0<a ∧ 0<b ∧ 0<h ∧ 2<d ∧ 1+h^2=d^2 ∧
  ∀ δ:ℝ,0<δ →
    let k := a*δ*h*(1/4-2/d^3)/d^2
    0<k ∧
    residue b (2*a+b) h d (k*h) (k*(side*d))=0 ∧
    residue b (2*a+b) h d (k*h) (k*(-(side*d)))≠0

lemma certify {a b h d u : ℝ} (ha : 0<a) (hb : 0<b) (hh : 0<h) (hd : 2<d)
    (e : 1+h^2=d^2) (j : u=1 ∨ u=-1)
    (yes : raw b (2*a+b) h (u*d)=0)
    (no : raw b (2*a+b) h (-(u*d))≠0) : miss a b h d u := by
  refine ⟨ha,hb,hh,hd,e,?_⟩
  intro δ hδ k
  have dd : 0<d := by linarith
  have y : (0:ℝ)<1/4-2/d^3 := by
    field_simp
    nlinarith [pow_lt_pow_left₀ hd (by norm_num : (0:ℝ)≤2) (by decide : (3:ℕ)≠0)]
  have hk : 0<k := by unfold k; positivity
  have E : (u*d)^2=d^2 := by rcases j with rfl|rfl <;> ring
  have n : u*d≠0 := by intro f; rw [f,zero_pow (by decide)] at E; nlinarith
  have w : u*d+h≠0 := by intro f; nlinarith [congrArg (fun z:ℝ=>z^2) (eq_neg_of_add_eq_zero_left f)]
  have t : -(u*d)+h≠0 := by
    intro f
    have : u*d=h := by linarith
    nlinarith
  refine ⟨hk,?_,?_⟩
  · rw [convert_root n w hk.ne' E,yes,mul_zero,zero_div]
  rw [convert_root (neg_ne_zero.mpr n) t hk.ne' (by rw [neg_sq,E])]
  exact div_ne_zero (mul_ne_zero two_ne_zero no) (pow_ne_zero _ hk.ne')

theorem both :
    miss 37 16 (15/8) (17/8) 1 ∧
    (let k : ℝ := 32/127
     let d := (1/k+k)/2
     let h := (1/k-k)/2
     miss ((h*(129/127)-1)/2) 1 h d (-1)) := by
  constructor
  · apply certify <;> norm_num [raw]
  dsimp only
  apply certify <;> norm_num [raw]

end
end Three.PhysicalLift
#print axioms Three.PhysicalLift.convert_root
#print axioms Three.PhysicalLift.certify
#print axioms Three.PhysicalLift.both
