import OrientRecord

/-! Obtain the reflected polynomial law using the same rates and the reflected joint level. -/
namespace Three.Orient
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace SpinEnergy Filter Topology
variable {m : Data} {r z : Snapshot} {n x y : V ℝ} {I : Set ℝ} {Q W : ℝ → Triple} {s t : ℝ} {k : ℕ} {c : Fin k → ℝ} {D : Set ℝ}


open Sampled

theorem reverse_record (n : V ℝ) {Z : Fin k → Snapshot}
    (u : ∀ i, (Z i).1.apart) (t : ℝ) (P : Sampled.Poly k) :
    point t (SpanSpace.flip n ∘ Z) (transform n P) = point t Z P := by
  have v : ∀ i, (SpanSpace.flip n (Z i)).1.apart :=
    fun i => ⟨(mirror_injective n).ne (u i).1,(mirror_injective n).ne (u i).2.1,
      (mirror_injective n).ne (u i).2.2⟩
  have y := record n (Z:=SpanSpace.flip n ∘ Z) v t
  rw [show SpanSpace.flip n ∘ (SpanSpace.flip n ∘ Z)=Z from funext fun i => undo_state n (Z i)] at y
  exact DFunLike.congr_fun y P

theorem law (h : n ≠ 0) (l : KeplerScale.Law m r c) :
    KeplerScale.Law m (SpanSpace.flip n r) c := by
  intro I Q W a s t y e i P b
  have z : ((swap n ∘ Q) s,(swap n ∘ W) s)=r :=
    (congrArg (SpanSpace.flip n) e).trans (undo_state n r)
  have g : ∀ᶠ u in 𝓝 t, watch (swap n ∘ Q) (swap n ∘ W) s c u (transform n P) = 0 := by
    filter_upwards [b,(times_open a.op).mem_nhds i] with u d w
    exact (reverse_record n (Z:=readings Q W s c u) (fun j => a.apart _ (w j)) u P).trans d
  have f := l (motion n a) y z i (transform n P) g
  intro u Z w
  exact (reverse_record n (Z:=Z) (fun j => (w j).1.1) u P).symm.trans
    (f u _ (fun j => back h (w j)))

theorem runs (h : n ≠ 0) (l : Runs m r D) : Runs m (SpanSpace.flip n r) D := by
  refine ⟨SpanSpace.valid n l.1,law h l.2.1,?_⟩
  intro k c a b o
  exact law h (l.2.2 c a b o)

end
end Three.Orient
