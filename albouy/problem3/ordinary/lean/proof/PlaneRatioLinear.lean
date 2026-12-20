import PlanePathFinal

/-! Five readings constant on a chosen line and independent transverse to it. -/
namespace Three.PlaneRatio
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame PlaneGap PlaneRead Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Axes n} {w x y : Coord} {r : Snapshot} {S : Set Snapshot} {f g : Phase}


abbrev Short := Fin 5 → ℝ

def raise (i : Fin 6) (u : Short) : Coord := i.insertNth (α:=fun _ => ℝ) 0 u

lemma r0 (i : Fin 6) (u : Short) : raise i u i = 0 := by
  rw [raise,Fin.insertNth_apply_same]

lemma rj (i : Fin 6) (u : Short) (j : Fin 5) : raise i u (i.succAbove j) = u j := by
  rw [raise,Fin.insertNth_apply_succAbove]

lemma rz (i : Fin 6) : raise i 0 = 0 := by
  funext j
  induction j using Fin.succAboveCases i
  · exact r0 i _
  exact rj i _ _

lemma continuous_raise (i : Fin 6) : Continuous (raise i) := by
  apply continuous_pi
  intro j
  induction j using Fin.succAboveCases i
  · simp only [r0];exact continuous_const
  rename_i j
  simp only [rj];exact continuous_apply _

def drop (i : Fin 6) (c : Short) (x : Coord) : Short :=
  fun j => x (i.succAbove j) - c j * x i

lemma translate (i : Fin 6) (c : Short) (x : Coord) (u : Short) :
    drop i c (x + raise i u) = drop i c x + u := by
  funext j
  simp only [drop,Pi.add_apply,rj,r0]
  ring

lemma choose (b : x ≠ y) : ∃ i c, drop i c x = drop i c y := by
  obtain ⟨i,u⟩ : ∃ i, x i ≠ y i := by
    by_contra! t
    exact b (funext t)
  refine ⟨i,fun j => (x (i.succAbove j)-y (i.succAbove j))/(x i-y i),?_⟩
  funext j
  dsimp only [drop]
  field_simp [sub_ne_zero.mpr u]
  ring

end
end Three.PlaneRatio
