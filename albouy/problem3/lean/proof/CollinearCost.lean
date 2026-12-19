import CollinearDrop

/-! Vary momentum along the line while holding the four rows fixed. -/
namespace Three.Collinear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {r : Snapshot} {i : Fin 3} {u v : Idx} {P : Ideal Phase}

open MvPolynomial


lemma shear (m : Data) (i : Fin 3) (v) : m.impulse Xcol 0 (row i v)=0 := by
  have d := m.impulse_law Xcol 0
  have b (j) : m.impulse Xcol 0 (Xcol j)=0 := congrFun (m.fixed_col Xcol 0 .x) j
  have x (j) : m.impulse Xcol 0 (velocity (.inl j))=m.c11*Xcol j := by
    have a := m.impulse_ve1 Xcol 0
    rw [smul_zero,sub_zero] at a
    exact congrFun a j
  have y (j) : m.impulse Xcol 0 (velocity (.inr j))= -(m.c12*Xcol j) := by
    have a := m.impulse_ve2 Xcol 0
    rw [smul_zero,zero_sub] at a
    exact congrFun a j
  rw [row,d.sub,prodD d,prodD d,b,b]
  cases v <;> simp only [atBase,axisIndex,Sum.elim_inl,Sum.elim_inr,id_eq,x,y] <;> ring

lemma cost (p : P.IsPrime) (h₀ : m.H-sc h∈P) (a : Xcol i∉P)
    (b : ∀ j, row i j∈P) :
    (projection P).height+5≤P.height := by
  obtain ⟨Q,q,w,u⟩ := m.release_h p h₀
  have e : projection P≤projection Q := fun _ z => u _ z (derivVec_C _ _)
  have g := drop q (fun l => a (w.le l)) (free i) (le_refl _) (fun j _ => u _ (b j) (shear m i j))
  rw [count] at g
  have r : (projection P).height+4≤Q.height :=
    le_trans (add_le_add_left (Ideal.height_mono e) _) (by simpa using g)
  rw [show (5:ℕ∞)=4+1 by norm_num,←add_assoc]
  exact (add_le_add_left r 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime w)

end
end Three.Collinear
