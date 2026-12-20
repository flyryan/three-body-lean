import KeplerScaleRead

/-! All clocks transform by the same positive time factor. -/
namespace Three.KeplerScale
noncomputable section
open RealPhase RealPhase.Data ScaleRay ScaleField Sampled Filter Topology
variable {m : Data} {I : Set ℝ} {Q V : ℝ → Triple} {a b s t : ℝ} {r z : Snapshot} {n : ℕ} {c : Fin n → ℝ}


def clock (a t : ℝ) := (a^3)⁻¹*t

theorem clock_cancel (k : 0<a) (t : ℝ) : a^3 * clock a t = t :=
  mul_inv_cancel_left₀ (pow_ne_zero _ k.ne') _

theorem back (k : 0<a) (Q V : ℝ → Triple) (t : ℝ) :
    change a (backQ a Q t,backV a V t) = (Q (a^3*t),V (a^3*t)) := by
  have g := undo k (Q (a^3*t),V (a^3*t))
  simpa only [backQ,backV,change,inv_inv] using g

theorem start (k : 0<a) (e : (Q s,V s) = change a r) :
    (backQ a Q (clock a s),backV a V (clock a s))=r := by
  have u : change a⁻¹ (change a r)=r := by simpa only [inv_inv] using undo (inv_pos.mpr k) r
  rw [←e] at u
  simpa only [backQ,backV,clock_cancel k,change,inv_inv] using u

theorem date (k : 0<a) (s b t : ℝ) :
    a^3 * (clock a s+b*t)=s+b*(a^3*t) := by
  rw [mul_add,clock_cancel k]
  ring

theorem dates (k : 0<a) (h : t ∈ times I s c) :
    clock a t ∈ times (timesAt a I) (clock a s) c := by
  intro i
  change a^3 * (clock a s + c i * clock a t) ∈ I
  rw [date k,clock_cancel k]
  exact h i

theorem observations (k : 0<a) (Q V : ℝ → Triple) (s t : ℝ) (c : Fin n → ℝ) :
    change a ∘ readings (backQ a Q) (backV a V) (clock a s) c t = readings Q V s c (a^3*t) := by
  funext i
  simp only [Function.comp_apply,readings,back k,date k]

end
end Three.KeplerScale
