module

public import Tilt.LocalTime
public import Tilt.Continuous

/-! The dichotomy at a physical instant. -/
@[expose] public section
noncomputable section
namespace Tilt
open Filter Set Topology
open scoped Matrix

variable {M : System} {I : Set ℝ} {q v : ℝ → Q ℝ} {r : ℝ} {u : ℝ}

namespace Clock
variable {C : Clock} {f : ℝ → V ℝ} {L : V C.FieldAt}
  {x y : Q C.FieldAt} {s : Bool} {i j : Idx}

theorem Triple.read_sym (a : C.Triple q x) (b : C.Vec f L)
    (cq : ContinuousAt q C.instant) (cf : ContinuousAt f C.instant)
    (n : f C.instant ≠ 0) (h : Sym L s i j x) :
    Sym (f C.instant) s i j (q C.instant) :=
  fun k => (b.move_read (a k) s).eq_at (a (Equiv.swap i j k)) (h k)
    (cont_move s cf (continuousAt_pi.mp cq k) n) (continuousAt_pi.mp cq _)

theorem Triple.out (a : C.Triple q x) (b : C.Triple v y) (d : C.Vec f L)
    (cq : ContinuousAt q C.instant) (cv : ContinuousAt v C.instant)
    (cf : ContinuousAt f C.instant) (n : f C.instant ≠ 0) (h : Verdict M r L x y) :
    Verdict M r (f C.instant) (q C.instant) (v C.instant) := by
  rcases h with ⟨e,p,w⟩ | ⟨e,i,j,s,ne,m,p,w⟩
  · exact Or.inl ⟨e,(a.comp_read d).eq_at (.zero C) p (cont_comp cq cf) continuousAt_const,
      (b.comp_read d).eq_at (.zero C) w (cont_comp cv cf) continuousAt_const⟩
  · exact Or.inr ⟨e,i,j,s,ne,m,a.read_sym d cq cf n p,b.read_sym d cv cf n w⟩

end Clock

/-- A local constancy assumption suffices. Collinear instants impose no constraint. -/
theorem Physical.instant (p : Physical M I q v) (hu : u ∈ I)
    (hl : M.angular (q u) (v u) ≠ 0) (hn : plane (q u) ≠ 0)
    (fixed : ∀ᶠ t in 𝓝 u, Inclined r (M.angular (q t) (v t)) (plane (q t))) :
    Verdict M r (M.angular (q u) (v u)) (M.centered (q u)) (M.centered (v u)) := by
  obtain ⟨C,rfl⟩ := Clock.exists_at u
  obtain ⟨x,y,a,b,w⟩ := p.track hu
  have cq := (p.first _ hu).continuousAt
  have cv := (p.second _ hu).continuousAt
  have cl := cont_angular M cq cv
  have read := a.angular b M
  have pl := a.plane_read
  have np : plane (M.centered x) ≠ 0 := by
    rw [M.plane_centered]
    exact pl.ne (.zero C) hn (cont_plane cq) continuousAt_const
  have nl := read.ne (.zero C) hl cl continuousAt_const
  have e : Inclined r (M.angular x y) (plane (M.centered x)) := by
    rw [M.plane_centered]
    exact read.angle pl (fixed.filter_mono C.near)
  exact (a.centered M).out (b.centered M) read (cont_centered M cq) (cont_centered M cv)
    cl hl (w.classify np nl e)

end Tilt
