module

public import LineMirror.Local

@[expose] public section
namespace LineMirror
noncomputable section
open scoped Matrix Classical
open Four Horizon Beam LineGuard LineCurve Set Filter Topology


open MvPolynomial

def atNat (q : Eqn) (a b : ℕ) : ℤ :=
  aeval ![(a:ℤ),(b:ℤ)+2] q

lemma natural {R : Type} [CommRing R] (q : Eqn) (a b : ℕ) :
    (atNat q a b : R)=aeval ![(a:R),(b:R)+2] q := by
  unfold atNat
  induction q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => rw [map_add,Int.cast_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,Int.cast_mul,hp,map_mul,aeval_X,aeval_X]
    fin_cases i <;> simp

lemma mod_ne {z : ℤ} (h : z≠0) {d : ℕ} (g : z.natAbs<d) :
    (z : ZMod d)≠0 := by
  intro e
  have y:=(ZMod.intCast_zmod_eq_zero_iff_dvd z d).mp e
  have f:=Int.natAbs_le_of_dvd_ne_zero y h
  simp at f
  omega

lemma avoid {q : Eqn} {n d : ℕ} (z : (atNat q n n : ZMod d) ≠ 0)
    (a b : ℕ) (s : (a : ZMod d)=n) (t : (b : ZMod d)=n) :
    aeval ![(a:ℝ),(b:ℝ)+2] q≠0 := by
  intro f
  rw [← natural] at f
  have x : atNat q a b=0:=Int.cast_eq_zero.mp f
  have y : (atNat q a b : ZMod d)=0:=by rw [x,Int.cast_zero]
  rw [natural,s,t,←natural] at y
  exact z y
lemma eventual {q : Eqn} (r : Residual q) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ d : ℕ in atTop, (atNat q n n : ZMod d)≠0 := by
  obtain ⟨s,B⟩ := (finite_along r.1).bddAbove
  obtain ⟨a,x⟩:=exists_nat_gt s
  filter_upwards [eventually_ge_atTop a] with n hn
  have f : atNat q n n ≠ 0 := by
    intro e
    have g : aeval ![(n:ℝ),(n:ℝ)+2] q=0 := by rw [←natural,e,Int.cast_zero]
    exact (not_le.mpr (x.trans_le (Nat.cast_le.mpr hn))) (B (a:=n) g)
  exact (eventually_gt_atTop _).mono fun _ hd => mod_ne f hd

theorem progression :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ d : ℕ in atTop, ∀ i j : ℕ,
      Possible ((n:ℝ)+d*i) ((n:ℝ)+d*j+2) ↔ i=j := by
  obtain ⟨q,r⟩:=residual
  filter_upwards [eventual r,eventually_gt_atTop 2] with n h u
  filter_upwards [h,eventually_gt_atTop 0] with d z v
  intro i j
  have h₀ (b : ℕ) : ((n+d*b:ℕ) : ZMod d)=n := by simp
  have y:=avoid z _ _ (h₀ i) (h₀ j)
  push_cast at y
  have a : (2:ℝ)<n:=by exact_mod_cast u
  rw [exact_at r (a.trans_le (le_add_of_nonneg_right (by positivity))) y]
  have p : (d:ℝ)≠0:=by positivity
  simp [p,eq_comm]
end

end LineMirror
