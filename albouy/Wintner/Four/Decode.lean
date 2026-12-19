module

public import Four.ShapeForce

/-! Recover the two frame accelerations from any independent pair of chords. -/
@[expose] public section
noncomputable section
namespace Four
open Tilt
open scoped Matrix
variable {F ι : Type} [Field F] {D : Derivation ℤ F F}
    {r a b c d : F} {q : Row ι F} {e f n u v : V F} {m : ι → F}

theorem Panel.solve (p : Panel D e f (a • u + b • v))
    (q : Panel D e f (c • u + d • v)) (ha : a ∈ still D)
    (hb : b ∈ still D) (hc : c ∈ still D) (hd : d ∈ still D) (ne : a*d-b*c ≠ 0) :
    Panel D e f u ∧ Panel D e f v := by
  have hi := (still D).inv_mem ((still D).sub_mem ((still D).mul_mem ha hd)
    ((still D).mul_mem hb hc))
  have A := ((p.scale hd).sub (q.scale hb)).scale hi
  have B := ((q.scale ha).sub (p.scale hc)).scale hi
  rw [show d • (a • u+b • v) - b • (c • u+d • v) = (a*d-b*c) • u by module,
    inv_smul_smul₀ ne] at A
  rw [show a • (c • u+d • v) - c • (a • u+b • v) = (a*d-b*c) • v by module,
    inv_smul_smul₀ ne] at B
  exact ⟨A,B⟩

def dd (D : Derivation ℤ F F) (u : V F) := diffV D (diffV D u)
def two (D : Derivation ℤ F F) (r : F) (u : V F) := r^2 • dd D (r • u)

theorem dd_linear (ha : a ∈ still D) (hb : b ∈ still D) (u v : V F) :
    dd D (a • u+b • v) = a • dd D u+b • dd D v := by
  simp only [dd,diffV_add,diffV_mul,(still_iff _).mp ha,(still_iff _).mp hb,zero_smul,add_zero]

variable [LinearOrder F] [IsStrictOrderedRing F] [Fintype ι] [Roots F]

omit [IsStrictOrderedRing F] in
theorem pair_accel (s : Flow D q m)
    (ha : a ∈ still D) (hb : b ∈ still D) {i j : ι}
    (g : q j-q i = a • (r • e)+b • (r • f)) :
    r^2 • (force m q j - force m q i) = a • two D r e + b • two D r f := by
  have z : dd D (q j-q i) = force m q j - force m q i := by
    rw [dd,diffV_sub,diffV_sub,s.newton,s.newton]
  rw [← z,g,dd_linear ha hb,smul_add,smul_comm _ a,smul_comm _ b]
  rfl

theorem Shape.panels (t : Shape D q r e f n) (s : Flow D q m) (w : Wide q) :
    Panel D e f (two D r e) ∧ Panel D e f (two D r f) := by
  obtain ⟨i,j,k,h⟩ := w
  obtain ⟨a,ha,b,hb,p⟩ := (t.constant i j).decode t.pos.ne'
  obtain ⟨c,hc,d,hd,z⟩ := (t.constant i k).decode t.pos.ne'
  rw [p,z,chart_cross] at h
  have ne : a*d-b*c ≠ 0 := fun g => h (by rw [g,zero_smul])
  refine Panel.solve ?_ ?_ ha hb hc hd ne
  · rw [←pair_accel s ha hb p,smul_sub]
    exact (t.force_panel s _).sub (t.force_panel s _)
  rw [←pair_accel s hc hd z,smul_sub]
  exact (t.force_panel s _).sub (t.force_panel s _)

end Four
