module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesLedger
public import ThreeBody.SpaceFlyoutCoulombImpactSeriesRadius

/-! # The ten scalar differential equations on Taylor coefficients -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
open scoped ComplexConjugate
namespace Tidal.LongRange
open Burrau
open Ejection (jacobi separation force)
open BoundedPair (lengthAt Outcome turn)
open RadialPhase (Clock Repeats)
open Average (leading torque coefficient depth minima)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3} {Q V P : Triple3}
  {e t T s a b c ℓ r θ γ v : ℝ} {x y w d W U A B C L : E}
  {Y X Z J g : ℝ → E} {n : ℕ}
open Ejection (Ejected Cycle.next Cycle.labels Cycle.masses)
open Flyout (innerMass outerMass inner_pos outer_pos)
open BoundedPair (binding binding_pos)
open RadialPhase (instant pairing)
open Detection (rho innerRadius outerRadius positive_gravity)
namespace Impact
variable {u h τ κ μ α β σ γ₀ η δ ι ω ε c₀ a₀ c₁ α₀ α₁ β₀ β₁ : ℝ}
  {q p q₁ p₁ ψ ρ ν ψ₁ F G φ : ℝ → ℝ}
  {N : Masses} {D' : Set ℝ} {f' : ℝ → Triple3} {e' : ℝ} {Q' V' : Triple3} {z : ℝ → Phase}
variable {c₂ c₃ s₀ s₁ s₂ s₃ ξ ζ χ η₀ : ℝ}
open Flyout (left right)
open Multipole
namespace ContactSeries
namespace Ledger
variable {m : Constants} {v₀ : Rows} {k₁ l₁ r₁ s₁ : ℝ → ℝ} (j₀ : Ledger m v₀ X Y k₁ l₁ r₁ s₁)
include j₀

lemma ac (n : ℕ) : n*v₀.a n=2*v₀.d n := by
  refine congrFun (j₀.a.delta.congr (j₀.d.scale 2) ?_) n
  filter_upwards [dot_delta j₀.ax j₀.ax] with u hu
  rw [hu]
  simp only [real_inner_comm (euler X u) (X u)]
  ring

lemma bc (n : ℕ) : n*v₀.b n=v₀.e n+v₀.f n := by
  refine congrFun (j₀.b.delta.congr (j₀.e.add j₀.f) ?_) n
  filter_upwards [dot_delta j₀.ax j₀.ay] with u hu
  exact hu

lemma cc (n : ℕ) : n*v₀.c n=2*v₀.g n := by
  refine congrFun (j₀.c.delta.congr (j₀.g.scale 2) ?_) n
  filter_upwards [dot_delta j₀.ay j₀.ay] with u hu
  rw [hu]
  simp only [real_inner_comm (euler Y u) (Y u)]
  ring

lemma dc (n : ℕ) : n*v₀.d n=v₀.h n-v₀.d n+
    convolution (v₀.coreF m) v₀.a n+convolution (v₀.tiltF m) v₀.b n := by
  refine congrFun (j₀.d.delta.congr (((j₀.h.sub j₀.d).add (j₀.k.mul j₀.a)).add (j₀.l.mul j₀.b)) ?_) n
  filter_upwards [dot_delta j₀.ax (euler_analytic j₀.ax),j₀.inn] with u hu hi
  rw [hu,hi]
  simp only [inner_add_right,real_inner_smul_right,inner_neg_right]
  ring

lemma ec (n : ℕ) : n*v₀.e n=v₀.i n-v₀.e n+
    convolution (v₀.coreF m) v₀.b n+convolution (v₀.tiltF m) v₀.c n := by
  refine congrFun (j₀.e.delta.congr (((j₀.i.sub j₀.e).add (j₀.k.mul j₀.b)).add (j₀.l.mul j₀.c)) ?_) n
  filter_upwards [dot_delta (euler_analytic j₀.ax) j₀.ay,j₀.inn] with u hu hi
  rw [hu,hi]
  simp only [inner_add_left,real_inner_smul_left,inner_neg_left]
  ring

lemma fc (n : ℕ) : n*v₀.f n=v₀.i n+3*v₀.f n+
    convolution (v₀.recoilF m) v₀.a n+convolution (v₀.outerF m) v₀.b n := by
  refine congrFun (j₀.f.delta.congr (((j₀.i.add (j₀.f.scale 3)).add (j₀.r.mul j₀.a)).add (j₀.t.mul j₀.b)) ?_) n
  filter_upwards [dot_delta j₀.ax (euler_analytic j₀.ay),j₀.out] with u hu ho
  rw [hu,ho]
  simp only [inner_add_right,real_inner_smul_right]
  ring

lemma gc (n : ℕ) : n*v₀.g n=v₀.j n+3*v₀.g n+
    convolution (v₀.recoilF m) v₀.b n+convolution (v₀.outerF m) v₀.c n := by
  refine congrFun (j₀.g.delta.congr (((j₀.j.add (j₀.g.scale 3)).add (j₀.r.mul j₀.b)).add (j₀.t.mul j₀.c)) ?_) n
  filter_upwards [dot_delta j₀.ay (euler_analytic j₀.ay),j₀.out] with u hu ho
  rw [hu,ho]
  simp only [inner_add_right,real_inner_smul_right,real_inner_comm (Y u) (X u)]
  ring

lemma hc (n : ℕ) : n*v₀.h n=(-2)*v₀.h n+
    2*convolution (v₀.coreF m) v₀.d n+2*convolution (v₀.tiltF m) v₀.e n := by
  refine congrFun (j₀.h.delta.congr (((j₀.h.scale (-2)).add ((j₀.k.mul j₀.d).scale 2)).add ((j₀.l.mul j₀.e).scale 2)) ?_) n
  filter_upwards [dot_delta (euler_analytic j₀.ax) (euler_analytic j₀.ax),j₀.inn] with u hu hi
  rw [hu,hi]
  simp only [inner_add_left,real_inner_smul_left,inner_neg_left,inner_add_right,real_inner_smul_right,inner_neg_right,real_inner_comm (euler X u) (X u),real_inner_comm (Y u) (euler X u)]
  ring

lemma ic (n : ℕ) : n*v₀.i n=2*v₀.i n+
    convolution (v₀.coreF m) v₀.f n+convolution (v₀.tiltF m) v₀.g n+
    convolution (v₀.recoilF m) v₀.d n+convolution (v₀.outerF m) v₀.e n := by
  refine congrFun (j₀.i.delta.congr (((((j₀.i.scale 2).add (j₀.k.mul j₀.f)).add (j₀.l.mul j₀.g)).add (j₀.r.mul j₀.d)).add (j₀.t.mul j₀.e)) ?_) n
  filter_upwards [dot_delta (euler_analytic j₀.ax) (euler_analytic j₀.ay),j₀.inn,j₀.out] with u hu hi ho
  rw [hu,hi,ho]
  simp only [inner_add_left,real_inner_smul_left,inner_neg_left,inner_add_right,real_inner_smul_right,real_inner_comm (euler X u) (X u)]
  ring

lemma jc (n : ℕ) : n*v₀.j n=6*v₀.j n+
    2*convolution (v₀.recoilF m) v₀.f n+2*convolution (v₀.outerF m) v₀.g n := by
  refine congrFun (j₀.j.delta.congr (((j₀.j.scale 6).add ((j₀.r.mul j₀.f).scale 2)).add ((j₀.t.mul j₀.g).scale 2)) ?_) n
  filter_upwards [dot_delta (euler_analytic j₀.ay) (euler_analytic j₀.ay),j₀.out] with u hu ho
  rw [hu,ho]
  simp only [inner_add_left,real_inner_smul_left,inner_add_right,real_inner_smul_right,real_inner_comm (euler Y u) (X u),real_inner_comm (euler Y u) (Y u)]
  ring

end Ledger
namespace Frame
variable {R : ℝ} (l : Frame M e D f τ d ℓ R X Y)
include l

theorem equations :
    Equations (constants M ℓ R) (rows (constants M ℓ R) X Y) := by
  obtain ⟨_,_,_,_,j₀⟩ := l.ledger
  exact ⟨j₀.central,j₀.first,j₀.second,j₀.ac,j₀.bc,j₀.cc,j₀.dc,j₀.ec,j₀.fc,j₀.gc,
    j₀.hc,j₀.ic,j₀.jc⟩

end Frame

end ContactSeries

end Impact

end Tidal.LongRange

end ThreeBody.Space
