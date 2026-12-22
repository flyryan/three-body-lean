module

public import RayCross

/-! Passing from the analytic grid to statements about the physical
separation only. -/
@[expose] public noncomputable section
namespace Drive.Ray
open Set Filter Real
open scoped Topology
open ThreeBody ThreeBody.Space ThreeBody.Space.Tidal ThreeBody.Space.Burrau
open ThreeBody.Space.Tidal.Scattering ThreeBody.Release Ephem
open Seven (masses)
variable {f : ℝ → Triple3} {ν t : ℝ} {R : ℝ → ℝ} {τ : ℕ → ℝ}

structure Index (R : ℝ → ℝ) (τ : ℕ → ℝ) (ν : ℝ) : Prop where
  rate : |ν-7.305105| ≤ 0.000174
  order : StrictMono τ
  phase : ∀ i, |ν*(τ i-72)-(target i+0.8060134)| ≤ 0.016
  critical : ∀ t, 72 ≤ t ∧ deriv R t = 0 ↔ ∃ i, τ i = t
  peak : ∀ i, IsLocalMax R (τ (2*i)) ∧ ¬ IsLocalMin R (τ (2*i)) ∧
    R (τ (2*i)) ∈ Ioo 1.0976 1.0999
  valley : ∀ i, IsLocalMin R (τ (2*i+1)) ∧ ¬ IsLocalMax R (τ (2*i+1)) ∧
    R (τ (2*i+1)) ∈ Ioo 0.00519 0.00730

lemma Model.height (m : Model f ν) (ht : 72 ≤ t) :
    16.289425*rangeAt f t ≤ 9*(1-C f t) ∧ 9*(1-C f t) ≤ 16.289941*rangeAt f t := by
  have r := (m.rates ht).size
  rw [show 9*(1-C f t) = energyRoot masses f t^2*rangeAt f t by
    change 9*(1-(1-energyRoot masses f t^2*rangeAt f t/gm masses)) = _
    rw [gm_first]
    ring]
  exact ⟨mul_le_mul_of_nonneg_right r.1 (norm_nonneg _),
    mul_le_mul_of_nonneg_right r.2 (norm_nonneg _)⟩

theorem Model.index (m : Model f ν) : ∃ τ, Index (rangeAt f) τ ν := by
  choose τ w using m.crossing
  have turn (i) := m.turn (w i)
  have loc (i) := m.locate (Ioo_subset_Icc_self (w i).interior) (w i).zero
  have start (i) := (m.cell (Ioo_subset_Icc_self (w i).interior)).1
  refine ⟨τ,m.rate,?_,fun i => (loc i).1,?_,?_,?_⟩
  · intro i j h
    exact (turn i).inside.2.trans_le ((m.ordered.monotone h).trans (turn j).inside.1.le)
  · intro t
    constructor
    · rintro ⟨ht,hz⟩
      obtain ⟨i,hi⟩ := m.cover ht
      exact ⟨i,((turn i).only hi hz).symm⟩
    rintro ⟨i,rfl⟩
    exact ⟨start i,(turn i).zero⟩
  · intro i
    have a := turn (2*i)
    have b := (loc (2*i)).2
    have c := m.height (start (2*i))
    rw [sign_even] at a b
    refine ⟨a.upper.1,a.upper.2,?_⟩
    constructor <;> linarith only [b.1,b.2,c.1,c.2]
  intro i
  have a := turn (2*i+1)
  have b := (loc (2*i+1)).2
  have c := m.height (start (2*i+1))
  rw [sign_odd] at a b
  refine ⟨a.lower.1,a.lower.2,?_⟩
  constructor <;> linarith only [b.1,b.2,c.1,c.2]

/-- The interval for the common rate can be eliminated at both ends
of a proposed finite cut. -/
theorem Index.cut (g : Index R τ ν) {N : ℕ} {T : ℝ} (hT : 72 ≤ T)
    (lo : target N+0.8060134+0.016 < 7.304931*(T-72))
    (hi : 7.305279*(T-72) < target (N+1)+0.8060134-0.016) :
    τ N < T ∧ T < τ (N+1) := by
  have b := abs_le.mp g.rate
  have v : ν > 0 := by linarith only [b.1]
  have u := mul_le_mul_of_nonneg_right (show 7.304931 ≤ ν by linarith only [b.1])
    (sub_nonneg.mpr hT)
  have w := mul_le_mul_of_nonneg_right (show ν ≤ 7.305279 by linarith only [b.2])
    (sub_nonneg.mpr hT)
  constructor <;> apply (mul_lt_mul_iff_right₀ v).mp
  · linarith only [u,lo,(abs_le.mp (g.phase N)).2]
  linarith only [w,hi,(abs_le.mp (g.phase (N+1))).1]

theorem Index.extended (g : Index R τ ν) :
    {t ∈ Icc (72:ℝ) 8889 | deriv R t = 0} = range (fun i : Fin 20502 => τ i) := by
  have a := g.cut (N:=20501) (T:=8889) (by norm_num)
    (by unfold target; push_cast; linarith only [pi_lt_d20])
    (by unfold target; push_cast; linarith only [pi_gt_d20])
  ext t
  constructor
  · rintro ⟨⟨ht,b⟩,d⟩
    obtain ⟨i,rfl⟩ := (g.critical t).mp ⟨ht,d⟩
    exact ⟨⟨i,g.order.lt_iff_lt.mp (b.trans_lt a.2)⟩,rfl⟩
  rintro ⟨i,rfl⟩
  have e := (g.critical (τ i)).mpr ⟨i,rfl⟩
  exact ⟨⟨e.1,(g.order.monotone (show i.val ≤ 20501 from Nat.le_of_lt_succ i.isLt)).trans
    a.1.le⟩,e.2⟩

theorem Index.count (g : Index R τ ν) :
    {t ∈ Icc (72:ℝ) 8889 | deriv R t = 0}.ncard = 20502 := by
  have h : Function.Injective (fun i : Fin 20502 => τ i) :=
    fun _ _ e => Fin.ext (g.order.injective e)
  rw [g.extended,Set.ncard_range_of_injective h,Nat.card_fin]

private lemma census (g : Index R τ ν) (P : ℝ → Prop) (j : ℕ) (hj : j ≤ 1)
    (stationary : ∀ t, P t → deriv R t = 0)
    (yes : ∀ i, P (τ (2*i+j))) (no : ∀ i, ¬ P (τ (2*i+(1-j)))) :
    {t ∈ Icc (72:ℝ) 8889 | P t}.ncard = 10251 := by
  let row (i : Fin 10251) := τ (2*i.val+j)
  have inj : Function.Injective row := by
    intro i k e
    have a : 2*i.val+j = 2*k.val+j := g.order.injective e
    exact Fin.ext (by omega)
  have eq : {t ∈ Icc (72:ℝ) 8889 | P t} = range row := by
    ext t
    constructor
    · rintro ⟨h,p⟩
      obtain ⟨i,rfl⟩ := (Set.ext_iff.mp g.extended t).mp ⟨h,stationary t p⟩
      by_cases a : i.val = 2*(i.val/2)+j
      · exact ⟨⟨i.val/2,by omega⟩,congrArg τ a.symm⟩
      exact (no (i.val/2) (by rw [show 2*(i.val/2)+(1-j)=i.val by omega]; exact p)).elim
    rintro ⟨i,rfl⟩
    have h := (Set.ext_iff.mp g.extended (row i)).mpr ⟨⟨2*i.val+j,by omega⟩,rfl⟩
    exact ⟨h.1,yes i⟩
  rw [eq,Set.ncard_range_of_injective inj,Nat.card_fin]

theorem Index.extrema (g : Index R τ ν) :
    {t ∈ Icc (72:ℝ) 8889 | IsLocalMax R t}.ncard = 10251 ∧
    {t ∈ Icc (72:ℝ) 8889 | IsLocalMin R t}.ncard = 10251 :=
  ⟨census g (IsLocalMax R) 0 (by decide) (fun _ h => h.deriv_eq_zero)
     (fun i => (g.peak i).1) (fun i => (g.valley i).2.1),
   census g (IsLocalMin R) 1 (by decide) (fun _ h => h.deriv_eq_zero)
     (fun i => (g.valley i).1) (fun i => (g.peak i).2.1)⟩

end Drive.Ray
