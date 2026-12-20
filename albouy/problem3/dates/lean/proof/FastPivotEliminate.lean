import FastPivotSum

/-! A relation on an open interval reduces to a shorter one. A single nonzero value suffices to recover it. -/
namespace Three.FastPivot
noncomputable section
open Filter Topology Set RealPhase RealPhase.Data FastGrid FastHead MvPolynomial
variable {m : Data} {n : ℕ} {c : Fin n → ℝ} {S : Set Snapshot} {I : Set ℝ}
variable {t s : ℝ} {p v : ℝ → Triple} {F G P Q : Code n}

variable {ι : Type} {A : Finset ι} {f g : ι → Code n} {a : ι → ℝ} {x : ℝ → Block n}

theorem eliminate [DecidableEq ι] {i : ι} (j : i ∈ A)
    (u : Runs m S c I x) (o : IsOpen I)
    (z : ∀ t ∈ I, value (x t) (combo A f a) = 0) :
    ∀ t ∈ I, value (x t) (combo (A.erase i) (fun k => cut m c (f i) (f k)) a) = 0 := by
  intro t v
  have y := (linear A a (fun j => slopes m c (f j))).deriv u v
  have r : (fun s => (0:ℝ)) =ᶠ[𝓝 t] (fun s => value (x s) (combo A f a)) := by
    filter_upwards [o.mem_nhds v] with s q
    exact (z s q).symm
  have b := (y.congr_of_eventuallyEq r).unique (hasDerivAt_const t 0)
  rw [reduce j,map_sub,map_mul,map_mul,b,z t v,mul_zero,mul_zero,sub_zero]

theorem restore [DecidableEq ι] {i : ι} (j : i ∈ A) (w : ¬Vanishes S (f i))
    (y : FastHead.Rigid m S c)
    (z : Vanishes S (combo (A.erase i) (fun k => cut m c (f i) (f k)) a))
    {r : Block n} (b : On S r) (e : value r (f i) ≠ 0)
    (v : value r (combo A f a) = 0) : Vanishes S (combo A f a) := by
  have h := linear A a (fun j => slopes m c (f j))
  obtain ⟨_,u,p⟩ := y (d:=0) h (slopes m c (f i)) (by
    intro q t
    have g := z q t
    rw [reduce j,map_sub,map_mul,map_mul] at g
    rw [zero_mul]
    linear_combination g) w
  rw [p r b] at v
  obtain rfl := (mul_eq_zero.mp v).resolve_right e
  intro r j
  rw [p r j,zero_mul]

end
end Three.FastPivot
