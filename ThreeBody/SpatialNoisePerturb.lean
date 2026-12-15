module

public import ThreeBody.SpatialNoiseNeighborhood

/-! # Measured errors in both launch velocities -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release

namespace Tidal.Shooting.Noise
open Slow _root_.ThreeBody.Space.Tidal.Shooting.Steps MeasureTheory
open Precise Reduce.Five Moments
open Tidal.BoundedPair (lengthAt)
open Tilt (mass initial)
open Slow.Tube
variable {p q k l r s a b t d ε R : ℝ} {n m i : ℕ} {D : Set ℝ} {f : ℝ → Triple3}
variable {u v : ℝ → ℝ}
/-- A combined error budget, in units of the sideways launch velocity.
Neither component has to be independent of the nominal draw. -/
def Perturb (p d : ℝ) (u v : ℝ → ℝ) :=
  ∀ k ∈ rightInterval, 1 ≤ u k ∧ |v k-k| + |u k-p|/384 ≤ d

lemma from_allowed (h : Allowed p u v) : Perturb p (69/(64*10^18)) u v := by
  intro k hk
  obtain ⟨hq,_,hs,he⟩ := h _ hk
  exact ⟨hq,by linarith only [hs,he]⟩

theorem unperturbed (hp : 1 ≤ p) : Perturb p 0 (fun _ => p) id :=
  fun _ _ => ⟨hp,by norm_num⟩

lemma valid (hd : d ≤ room) (h : Perturb p d u v) (hk : k ∈ rightInterval) :
    |v k| ≤ 1/100 := by
  have he := (h k hk).2
  have hh : |v k-k| ≤ room := by linarith only [he,hd,abs_nonneg (u k-p)]
  rw [room,abs_le] at hh
  rw [rightInterval,mem_Icc] at hk
  rw [abs_le]
  constructor <;> linarith

lemma nearby (hp : 1 ≤ p) (h : Perturb p d u v) (hk : k ∈ rightInterval) (i : ℕ) :
    |(v k-(Curve.constant (h k hk).1).contact i)-(k-(Curve.constant hp).contact i)| ≤ d := by
  let g := Curve.constant hp
  let G := Curve.constant (h k hk).1
  have hc := contact_speed (h k hk).1 hp i
  rw [show v k-G.contact i-(k-g.contact i)=v k-k-(G.contact i-g.contact i) by ring]
  have he := abs_sub (v k-k) (G.contact i-g.contact i)
  linarith only [he,hc,(h k hk).2]

end Tidal.Shooting.Noise

end ThreeBody.Space
