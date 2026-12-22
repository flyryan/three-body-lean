module

public import LineGauge.Project

@[expose] public section
namespace LineGauge
noncomputable section
open scoped Matrix Classical
open Four (Label)
open LineJet LineRibbon LineAdapt LineBasis Beam Strait LineGuard

namespace Rows
variable {r : ℝ} {b : Bool} {e p d : ℝ} {m Z : List4} {s : Data}

def w (m : List4) (r : ℝ) (b : Bool) (e : ℝ) (i j : ℕ) :=
  response m (x r) (chart b e) (rest b) (fun u v=>u^i*v^j)

def moment (m : List4) (r : ℝ) (b : Bool) (e : ℝ) (i j : ℕ) :=
  project r b e (w m r b e i j)

lemma distinguish (h : 0<r) {i j : Label} (f : i≠j) : x r j - x r i ≠ 0 := by
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    rcases LinePencil.labels j with rfl|rfl|rfl|rfl <;>
    first | exact False.elim (f rfl) | simp only [x,Matrix.cons_val];linarith

lemma ratio (h : 0<r) (p d : ℝ) {i j : Label} (f : i≠j) :
    rel (x r) (p • x r+d • chart b e) i j =
      p+d*rel (x r) (chart b e) i j := by
  have z:=distinguish h f
  simp only [rel,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma origin (t : Trace m (x r) (p • x r+d • chart b e) Z s) :
    (fun i=>w m r b e 0 0 i-w m r b e 0 0 0) = (-1:ℝ) • x r := by
  funext i
  have z:=t.read (fun u v=>u^0*v^0) i
  change _=mix _ _ _ (direct s 0 0) i at z
  rw [t.entry.axis,t.normalized] at z
  simpa [w,response,mix,triple] using z

lemma first (t : Trace m (x r) (p • x r+d • chart b e) Z s) :
    (fun i=>response m (x r) (p • x r+d • chart b e) Z (fun u _=>u) i-
      response m (x r) (p • x r+d • chart b e) Z (fun u _=>u) 0)=Z := by
  funext i
  have z:=t.read (fun u v=>u^1*v^0) i
  change _=mix _ _ _ (direct s 1 0) i at z
  rw [t.entry.side] at z
  simpa [mix,triple] using z

lemma project_x (r : ℝ) (b : Bool) (e : ℝ) :
    project r b e (x r)=triple 1 0 0 := by
  have z:=read_pack r b e (triple 1 0 0)
  have k : pack r b e (triple 1 0 0)=x r := by funext i;simp [pack,mix,triple]
  rwa [k] at z

lemma center (t : Trace m (x r) (p • x r+d • chart b e) Z s) :
    moment m r b e 0 0=triple (-1) 0 0 := by
  rw [moment,← same,origin t,map_smul,project_x]
  funext j
  cases j <;> simp [triple]
end Rows

end
end LineGauge
