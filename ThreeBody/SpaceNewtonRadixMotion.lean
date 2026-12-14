module

public import ThreeBody.SpaceNewtonRadixPricing

/-! # Reading position, speed and the force polynomials at every real time. -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Newton

variable {M : Masses} {d α β ρ σ x y h t s z : ℝ} {u v w : E} {P Q V A B : Triple3}
  {F : ℝ → Triple3} {D : Set ℝ} {i j k n : ℕ}

namespace Radix
open Ribbon Finset
variable {p n m a b i j l w k : ℕ} {f g : ℕ → ℕ}

namespace Tile
open Local Search
variable {g : Tile} {L : Law} {J : Whole} {a₀ a₁ : Box} {γ : ℚ} {r : Bodies Word}

def path (g : Tile) := path9 g.scale g.spec g.q
def speedPath (g : Tile) := path9 g.scale g.spec.trim g.tangent
def accelPath (g : Tile) := path9 g.scale g.spec.trim.trim g.second
def optic (g : Tile) (u : Word) (t : ℝ) := u.eval g.spec t / g.scale
def kick (g : Tile) (t : ℝ) : Triple3 :=
  let z := gaps (read9 g.spec g.q t)
  (g.uvw.1.2.2.eval g.spec t • z.1,
   g.uvw.2.1.2.2.eval g.spec t • z.2.1,
   g.uvw.2.2.2.2.eval g.spec t • z.2.2)
def drive (g : Tile) (t : ℝ) := ((g.scale:ℝ)^2)⁻¹ • g.kick t

lemma drive_eq (g : Tile) (i : Pair) (t : ℝ) :
    pick i (g.drive t) = g.optic (pick i g.uvw).2.2 t • edge i (g.path t) := by
  rw [path,path9,edge_smul,optic,div_eq_mul_inv,smul_smul,drive,
    pow_two,mul_inv,← smul_smul]
  cases i <;> simp only [pick,kick,Prod.smul_fst,Prod.smul_snd,edge,smul_smul] <;>
    congr 1 <;> ring

variable (hg : Paid L γ a₀ g)
include hg

lemma Paid.clean_v : Clean g.spec.trim g.tangent := hg.body.next hg.spec
lemma Paid.clean_a : Clean g.spec.trim.trim g.second := hg.clean_v.next hg.once
lemma Paid.dq_dt (t : ℝ) : HasDerivAt g.path (g.speedPath t) t :=
  hg.body.deriv hg.spec _ t
lemma Paid.dv_dt (t : ℝ) : HasDerivAt g.speedPath (g.accelPath t) t :=
  hg.clean_v.deriv hg.once _ t

lemma Paid.body_code (t : ℝ) :
    Read g.chart 0 t (encode9 g.spec g.q) (read9 g.spec g.q t) :=
  hg.body.read hg.spec rfl rfl t

lemma Paid.edge_code (i : Pair) (t : ℝ) :
    Read3 g.chart 0 t (pick i g.edges) (edge i (read9 g.spec g.q t)) :=
  (hg.body_code t).sides.pick i

lemma Paid.kick_code (t : ℝ) :
    Read g.chart 0 t (zip3 filledForce g.edges g.lenses) (g.kick t) := by
  have hu := (hg.body_code t).sides
  exact ⟨hu.1.smul (hg.optics.1.2.2.says hg.spec t),
    hu.2.1.smul (hg.optics.2.1.2.2.says hg.spec t),
    hu.2.2.smul (hg.optics.2.2.2.2.says hg.spec t)⟩

lemma Paid.defect_read (hl : L.Matches M) (t : ℝ) :
    Read g.chart 0 t (g.defect L)
      ((((clear L).den:ℝ) * (g.scale:ℝ)^2) •
        (gravity M (g.drive t) - g.accelPath t)) := by
  have hs : 0 < (g.scale:ℝ) := by exact_mod_cast hg.scale_pos
  rw [drive,gravity_smul,accelPath,path9,smul_sub,smul_smul,smul_smul,
    show ((clear L).den:ℝ) * (g.scale:ℝ)^2 * ((g.scale:ℝ)^2)⁻¹ =
      (clear L).den by field_simp,
    show ((clear L).den:ℝ) * (g.scale:ℝ)^2 * (g.scale:ℝ)⁻¹ =
      (clear L).den * (g.scale:ℝ) by field_simp]
  exact read_balance hl (hg.kick_code t) (hg.clean_a.read hg.twice rfl rfl t)

lemma Paid.linear_cost (hl : L.Matches M) (ht : |t| ≤ 1) :
    ‖gravity M (g.drive t) - g.accelPath t‖ ≤ 3*(g.error:ℝ) := by
  obtain ⟨h₁,h₂,h₃⟩ := hg.defect_read hl t
  obtain ⟨e₁,e₂,e₃⟩ := hg.vector
  have hx : |(0:ℝ)| ≤ 1 := by norm_num
  have hu := join_bound (pass_bound h₁ hg.chart_pos e₁ hx ht)
    (pass_bound h₂ hg.chart_pos e₂ hx ht) (pass_bound h₃ hg.chart_pos e₃ hx ht)
  have hs : 0 < (g.scale:ℝ) := by exact_mod_cast hg.scale_pos
  have hd : 1 ≤ ((clear L).den:ℝ) := by exact_mod_cast clear_positive L
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at hu
  rw [error,Layout.error_eq,← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hd)
    (norm_nonneg _)).trans hu

end Tile

end Radix

end Newton

end ThreeBody.Space
