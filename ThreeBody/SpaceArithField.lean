module

public import ThreeBody.SpaceArithStencil

/-! # Executable sphere field with shared edge data and an explicit refinement proof -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

namespace Arithmetic

variable {α : Type} {A : Ops α} {Rel : α → ℝ → Prop}
  {P : Params α} {M : Masses} {e δ : ℝ} {x : Sphere} {v : Coord → α}

def Ops.correct (A : Ops α) (r : α) (q : Tri α) (u y : Quad α) : Quad α :=
  zip4 A.sub (A.scale4 r y) (A.scale4 (A.literal 2) (A.transpose u q))

lemma Models.correct (H : Models A Rel) {r : α} {r' : ℝ} {q : Tri α} {q' : E}
    {u y : Quad α} {u' y' : U} (hr : Rel r r') (hq : Rel3 Rel q q')
    (hu : Rel4 Rel u u') (hy : Rel4 Rel y y') :
    Rel4 Rel (A.correct r q u y) (r' • y' - (2:ℝ) • Lt u' q') :=
  H.sub4 (H.scale4 hr hy) (H.scale4 H.two (H.transpose hu hq))

/-- Compute one common gauge correction and apply it to each momentum. -/
def adjust (A : Ops α) (v : Row α) (S : Stencil α) : Block α :=
  let u := v.1.1
  let d := S.first
  let f := S.second
  let g := S.third
  let q := A.plus3 (A.plus3 d.flux f.flux) g.flux
  let r := S.r
  let raw := (A.scaleTriple r (d.velocity,f.velocity,g.velocity),
    A.correct r q u.1 d.force,A.correct r q u.2.1 f.force,A.correct r q u.2.2 g.force)
  A.scaleBlock v.2.2 raw

lemma RelTriple.form {a b c : Quad α} {r s t : U}
    (ha : Rel4 Rel a r) (hb : Rel4 Rel b s) (hc : Rel4 Rel c t) :
    RelTriple Rel (a,b,c) (r,s,t) := ⟨ha,hb,hc⟩

lemma RelBlock.form {a b : Triple α} {r s : Bodies U}
    (ha : RelTriple Rel a r) (hb : RelTriple Rel b s) :
    RelBlock Rel (a,b) (r,s) := ⟨ha,hb⟩

lemma adjust_spec (H : Models A Rel) {a : Row α} {S : Stencil α}
    (h : RelRow Rel a x) (hs : RelStencil Rel S M e x) :
    RelBlock Rel (adjust A a S) (n M e x) := by
  have d := hs.first
  have f := hs.second
  have g := hs.third
  have q := H.plus3 (H.plus3 d.flux f.flux) g.flux
  have r := hs.r
  have velocities := H.scaleTriple r (RelTriple.form d.velocity f.velocity g.velocity)
  have w₁ := H.correct r q h.p.u.one d.force
  have w₂ := H.correct r q h.p.u.two f.force
  have w₃ := H.correct r q h.p.u.three g.force
  exact H.scaleBlock h.height (RelBlock.form velocities (RelTriple.form w₁ w₂ w₃))

def frame (A : Ops α) (P : Params α) (v : Row α) : Block α × α :=
  let S := stencil A P v
  (adjust A v S,S.l)

lemma frame_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    {a : Row α} (h : RelRow Rel a x) :
    RelBlock Rel (frame A P a).1 (n M e x) ∧ Rel (frame A P a).2 (ell x) := by
  have hs := stencil_spec H hp h
  exact ⟨adjust_spec H h hs,hs.l⟩

def vectorField (A : Ops α) (P : Params α) (v : Row α) : Row α :=
  let F := frame A P v
  let c := A.add (A.dotBlock v.1 F.1) (A.mul v.2.1 F.2)
  (zipBlock A.sub F.1 (A.scaleBlock c v.1),
    A.sub F.2 (A.mul c v.2.1),A.mul (A.neg c) v.2.2)

theorem vectorField_spec (H : Models A Rel) (hp : Represents Rel P M e δ)
    {a : Row α} (h : RelRow Rel a x) :
    RelRow Rel (vectorField A P a) (sphereField M e x) := by
  obtain ⟨hn,hl⟩ := frame_spec H hp h
  have hc := H.add (H.dotBlock h.p hn) (H.mul h.time hl)
  exact ⟨H.subBlock hn (H.scaleBlock hc h.p),H.sub hl (H.mul hc h.time),
    H.mul (H.neg hc) h.height⟩

def field (A : Ops α) (P : Params α) (v : Coord → α) : Coord → α :=
  output (vectorField A P (input v))

theorem field_spec (H : Models A Rel) (hp : Represents Rel P M e δ) (hv : Tracks Rel v x) :
    Tracks Rel (field A P v) (sphereField M e x) :=
  (vectorField_spec H hp hv.input_spec).output_spec


end Arithmetic

end ThreeBody.Space
