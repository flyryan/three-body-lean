import SweepRadial

/-! Even an invariant component with six constraints must contain
a noncollinear state. This holds for every prescribed angular vector. -/
namespace Three.RealPhase.Data
noncomputable section
open Restriction Symmetry Line
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}

theorem noncollinear_six (s : S ⊆ m.shell h ℓ)
    (p : (equationsOf S).IsPrime) (d : m.Invariant (equationsOf S))
    (t : (equationsOf S).height≤6) : ∃ r∈S, area r≠0 := by
  by_contra! straight
  let P := equationsOf S
  obtain ⟨r,w⟩ := has_snapshot p
  have n (l) : normalXY l∈P := by
    rintro _ ⟨x,k,rfl⟩
    exact congrFun ((read_area (s k).1).trans (straight x k)) l
  obtain ⟨i,j,a,b⟩ := active m (s w).1 (straight _ w) w
  obtain ⟨e,k⟩ := joint_le.mp (level_below s)
  let c := m.impulse_law Xcol 0
  let Q := core c P
  let U := core (Line.law m i) Q
  let W := core (Line.law m j) U
  have q : Q.IsPrime := core_prime sc c p
  have y : U.IsPrime := core_prime sc (Line.law _ _) q
  have z : W.IsPrime := core_prime sc (Line.law _ _) y
  have r₀ : Q<P := energy_drop m p e
  have r₁ : U<Q := proper_core _ (preserve_normal m d n j) (fun x => a (r₀.le x))
  have r₂ : W<U := proper_core _ (core_fixed _ (Line.diag m i) (preserve_normal m d n i))
    (fun x => b (r₀.le (r₁.le x)))
  have t₀ := rank_step p q r₀ (n:=5) (by norm_num;exact t)
  have t₁ := rank_step q y r₁ (n:=4) (by norm_num;exact t₀)
  have t₂ := rank_step y z r₂ (n:=3) (by norm_num;exact t₁)
  have g (l) : m.errL ℓ l∈Q := by
    refine core_fixed c ?_ (k l)
    rw [m.basis_imp,cross_self,cross_zero,zero_add];rfl
  have o (v l) : push m v (m.errL ℓ l)∈Q := by
    apply core_fixed c (Line.constant m v _ _ _)
    rintro _ ⟨x,L,rfl⟩
    exact impulse_on_line (s L).1 (straight _ L) _ _ _
  have angular (l) : m.errL ℓ l∈W :=
    core_once (Line.law m j)
      (core_once (Line.law m i) (g l) (o i l) (Line.constant m i _ _ _))
      (core_fixed _ (Line.constant m j _ _ _) (o j l)) (Line.constant m j _ _ _)
  obtain ⟨l,hp⟩ := m.noncol_low z angular t₂
  exact hp (core_fixed _ (congrFun (m.fixed_normal _ _) l)
    (core_fixed _ (congrFun (m.fixed_normal _ _) l)
      (core_fixed _ (congrFun (m.fixed_normal _ _) l) (n l))))

end
end Three.RealPhase.Data
