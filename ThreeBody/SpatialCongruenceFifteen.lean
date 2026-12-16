module

public import ThreeBody.SpatialCongruenceRelease

/-! # Unknown masses and moving bodies from fifteen scalar readings -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Congruence

open scoped RealInnerProductSpace
open ThreeBody.Release hiding distances
open Sides
open Tidal.Ejection.Frame (send)
variable {M : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {R : E ≃ₗᵢ[ℝ] E} {x y z u v w : E} {t e : ℝ}

open Weighing (Bends Strict)
variable {N : Masses}

lemma lengths_of {n : ℕ} (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (he : Observations n f g) : distances P = distances Q := by
  have hh := he 0 (Nat.zero_le n)
  simp only [iteratedDeriv_zero,H.position,K.position] at hh
  exact Prod.ext hh.1 (Prod.ext hh.2.1 hh.2.2)

lemma convert_unfixed {A i j k B r s t : ℝ} {n : ℕ}
    (H : Sides.Dynamics A i j k (observed f)) (K : Sides.Dynamics B r s t (observed g))
    (h : Observations n f g) : Three n (observed f) (observed g) := by
  have hf := (H.regular n).1.sizes
  have hg := (K.regular n).1.sizes
  have hh {x y : Trace} (p : Same n x x) (q : Same n y y)
      (he : ∀ m ≤ n, iteratedDeriv m x 0 = iteratedDeriv m y 0) :
      Same n (fun t => x t ^ 2) (fun t => y t ^ 2) :=
    Same.sq ⟨p.left,q.left,he⟩
  exact ⟨hh (sqrt_row H.first.pos hf.a) (sqrt_row K.first.pos hg.a) (fun m hm => (h m hm).1),
    hh (sqrt_row H.second.pos hf.b) (sqrt_row K.second.pos hg.b) (fun m hm => (h m hm).2.1),
    hh (sqrt_row H.third.pos hf.c) (sqrt_row K.third.pos hg.c) (fun m hm => (h m hm).2.2)⟩

lemma bend_entry {x y : Trace} (h : Same 3 x y) :
    Weighing.curvature x = Weighing.curvature y :=
  congrArg (fun t : ℝ => t / 2) h.drop.shift.shift.value

lemma bends_of (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (ho : Sundman.ordinary P) (hp : Sundman.ordinary Q) (he : Observations 3 f g) :
    Bends f = Bends g := by
  have hu := convert_unfixed (dynamics H ho) (dynamics K hp) he
  simp only [Bends,Prod.mk.injEq]
  exact ⟨bend_entry hu.a,bend_entry hu.b,bend_entry hu.c⟩

/-- With a fixed gravity constant and a noncollinear, non-equilateral launch,
15 scalars determine both the masses and the orbit up to frame. -/
theorem fifteen (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hs : Strict P) (hn : ¬Equilateral P) (hg : M.G=N.G)
    (hv : distances V = distances W) (hh : Observations 3 f g) :
    M=N ∧ Together P V Q W D F f g := by
  have hr := lengths_of H K hh
  have hb := bends_of H K hs.ordinary (hs.transfer hr).ordinary hh
  exact moving_identify H K hs hn hr hv hb hg hh

end ThreeBody.Space.Congruence
