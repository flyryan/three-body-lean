import KeplerScaleMotion

/-! Rescale the time variable and every recorded coordinate, including positive distances and their reciprocals. -/
namespace Three.KeplerScale
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField Sampled Filter Topology
variable {m : Data} {I : Set ℝ} {Q V : ℝ → Triple} {a b s t : ℝ} {r z : Snapshot} {n : ℕ} {c : Fin n → ℝ}


open MvPolynomial

def unitFactor (a : ℝ) : Symbols → ℝ
  | .inl _ => a^2
  | .inr (.inl _) => a⁻¹
  | .inr (.inr (.inl _)) => a^2
  | .inr (.inr (.inr _)) => (a^2)⁻¹

def scaleVar (a : ℝ) (i : Sampled.Var n) : ℝ := i.elim (a^3) (fun d => unitFactor a d.2)

def rescale (a : ℝ) : Sampled.Poly n →+* Sampled.Poly n :=
  eval₂Hom C (fun j => C (scaleVar a j) * X j)

theorem component (k : 0<a) (e : r.1.apart) (j : Symbols) :
    observe (relative (change a r)) (symbols j) =
      unitFactor a j * observe (relative r) (symbols j) := by
  have g := read_raw r.1 r.2 (a^2) a⁻¹ 0 e (by positivity) j
  have h := read_raw r.1 r.2 1 1 0 e one_pos j
  rw [radial_zero] at g
  rw [radial_zero,unit3,unit3] at h
  change observe (relative (times3 (a^2) r.1,times3 a⁻¹ r.2)) (symbols j) = _
  rw [g,h]
  rcases j with j|j|j|j <;> simp [unitFactor,raw]

theorem record (k : 0<a) (t : ℝ) {Z : Fin n → Snapshot} (v : ∀ j, (Z j).1.apart) :
    (point t Z).comp (rescale a) = point (a^3*t) (change a ∘ Z) := by
  apply MvPolynomial.ringHom_ext
  · intro b
    simp only [RingHom.comp_apply,rescale,eval₂Hom_C,point,eval_C]
  intro j
  simp only [RingHom.comp_apply,rescale,eval₂Hom_X',map_mul,point,eval_C,eval_X]
  rcases j with _ | ⟨i,j⟩
  · rfl
  exact (component k (r:=Z i) (v i) j).symm

end
end Three.KeplerScale
