module

public import ThreeBody.SpaceForms

/-! # Degree certificates for all factors of the spatial vector field -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

section
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {d m : ℕ}

lemma HPoly.hopf {u w : D → U} (hu : HPoly d u) (hw : HPoly m w) :
    HPoly (d+m) (fun v => B (u v) (w v)) := (hu.bilin hw Lmap).scale (1/2:ℝ)

lemma HPoly.tangent {u w x y : D → U}
    (hu : HPoly 1 u) (hw : HPoly 1 w) (hx : HPoly 5 x) (hy : HPoly 5 y) :
    HPoly 6 (fun v => db (u v) (w v) (x v) (y v)) :=
  (hx.hopf hw).add (hu.hopf hy)

lemma HPoly.cotangent {u : D → U} {q : D → E} (hu : HPoly d u) (hq : HPoly m q) :
    HPoly (d+m) (fun v => Lt (u v) (q v)) := hu.bilin hq Ltmap

lemma HPoly.X {a : D → ℝ} {q : D → E} {u w : D → U}
    (ha : HPoly 4 a) (hq : HPoly 4 q) (hu : HPoly 1 u) (hw : HPoly 1 w) :
    HPoly 5 (fun v => Space.X (a v) (q v) (u v) (w v)) :=
  ((ha.divide 4).smul hw).add ((hu.cotangent hq).scale (1/2:ℝ))

lemma HPoly.Y {a : D → ℝ} {q : D → E} {u w : D → U}
    (ha : HPoly 4 a) (hq : HPoly 4 q) (hu : HPoly 1 u) (hw : HPoly 1 w) :
    HPoly 5 (fun v => Space.Y (a v) (q v) (u v) (w v)) :=
  ((ha.left (-2)).smul hu).sub ((hw.cotangent hq).scale (1/2:ℝ))

end

lemma phase_one : HPoly 1 (fun v : Sphere => v.1) := (HPoly.identity Sphere).fst
lemma time_one : HPoly 1 (fun v : Sphere => v.2.1) := (HPoly.identity Sphere).snd.fst
lemma height_one : HPoly 1 (fun v : Sphere => v.2.2) := (HPoly.identity Sphere).snd.snd

lemma r₁_two : HPoly 2 (fun v : Sphere => r₁ v.1) := phase_one.fst.fst.normSq

lemma b₁_two : HPoly 2 (fun v : Sphere => b₁ v.1) :=
  phase_one.fst.fst.hopf phase_one.snd.fst

lemma hd₁_two (M : Masses) : HPoly 2 (fun v : Sphere => hd₁ M v.2.2 v.1) :=
  ((phase_one.snd.fst.normSq.left (α₁ M)).divide 8).sub (height_one.square.right (c₁ M))

lemma r₂_two : HPoly 2 (fun v : Sphere => r₂ v.1) := phase_one.fst.snd.fst.normSq

lemma b₂_two : HPoly 2 (fun v : Sphere => b₂ v.1) :=
  phase_one.fst.snd.fst.hopf phase_one.snd.snd.fst

lemma hd₂_two (M : Masses) : HPoly 2 (fun v : Sphere => hd₂ M v.2.2 v.1) :=
  ((phase_one.snd.snd.fst.normSq.left (α₂ M)).divide 8).sub (height_one.square.right (c₂ M))

lemma r₃_two : HPoly 2 (fun v : Sphere => r₃ v.1) := phase_one.fst.snd.snd.normSq

lemma b₃_two : HPoly 2 (fun v : Sphere => b₃ v.1) :=
  phase_one.fst.snd.snd.hopf phase_one.snd.snd.snd

lemma hd₃_two (M : Masses) : HPoly 2 (fun v : Sphere => hd₃ M v.2.2 v.1) :=
  ((phase_one.snd.snd.snd.normSq.left (α₃ M)).divide 8).sub (height_one.square.right (c₃ M))

lemma R_two : HPoly 2 (fun v : Sphere => R v.1) := (r₁_two.add r₂_two).add r₃_two

lemma vol_six : HPoly 6 (fun v : Sphere => vol v.1) := (r₁_two.mul r₂_two).mul r₃_two

lemma D₁_four (M : Masses) : HPoly 4 (fun v : Sphere => D₁ M v.1) :=
  ((r₃_two.left (-M.m₂⁻¹)).smul b₂_two).add ((r₂_two.left (-M.m₁⁻¹)).smul b₃_two)

lemma hA₁_four (M : Masses) (e : ℝ) : HPoly 4 (fun v : Sphere => hA₁ M e v.2.2 v.1) :=
  (((r₃_two.mul (hd₂_two M)).add (r₂_two.mul (hd₃_two M))).sub
    ((b₂_two.inner b₃_two).left M.m₃⁻¹)).sub ((r₂_two.left e).mul r₃_two)

lemma X₁_five (M : Masses) : HPoly 5 (fun v : Sphere => X₁ M v.1) :=
  ((r₂_two.left (α₁ M)).mul r₃_two).X (D₁_four M) phase_one.fst.fst phase_one.snd.fst

lemma hY₁_five (M : Masses) (e : ℝ) : HPoly 5 (fun v : Sphere => hY₁ M e v.2.2 v.1) :=
  (hA₁_four M e).Y (D₁_four M) phase_one.fst.fst phase_one.snd.fst

lemma D₂_four (M : Masses) : HPoly 4 (fun v : Sphere => D₂ M v.1) :=
  ((r₁_two.left (-M.m₃⁻¹)).smul b₃_two).add ((r₃_two.left (-M.m₂⁻¹)).smul b₁_two)

lemma hA₂_four (M : Masses) (e : ℝ) : HPoly 4 (fun v : Sphere => hA₂ M e v.2.2 v.1) :=
  (((r₁_two.mul (hd₃_two M)).add (r₃_two.mul (hd₁_two M))).sub
    ((b₃_two.inner b₁_two).left M.m₁⁻¹)).sub ((r₃_two.left e).mul r₁_two)

lemma X₂_five (M : Masses) : HPoly 5 (fun v : Sphere => X₂ M v.1) :=
  ((r₃_two.left (α₂ M)).mul r₁_two).X (D₂_four M) phase_one.fst.snd.fst phase_one.snd.snd.fst

lemma hY₂_five (M : Masses) (e : ℝ) : HPoly 5 (fun v : Sphere => hY₂ M e v.2.2 v.1) :=
  (hA₂_four M e).Y (D₂_four M) phase_one.fst.snd.fst phase_one.snd.snd.fst

lemma D₃_four (M : Masses) : HPoly 4 (fun v : Sphere => D₃ M v.1) :=
  ((r₂_two.left (-M.m₁⁻¹)).smul b₁_two).add ((r₁_two.left (-M.m₃⁻¹)).smul b₂_two)

lemma hA₃_four (M : Masses) (e : ℝ) : HPoly 4 (fun v : Sphere => hA₃ M e v.2.2 v.1) :=
  (((r₂_two.mul (hd₁_two M)).add (r₁_two.mul (hd₂_two M))).sub
    ((b₁_two.inner b₂_two).left M.m₂⁻¹)).sub ((r₁_two.left e).mul r₂_two)

lemma X₃_five (M : Masses) : HPoly 5 (fun v : Sphere => X₃ M v.1) :=
  ((r₁_two.left (α₃ M)).mul r₂_two).X (D₃_four M) phase_one.fst.snd.snd phase_one.snd.snd.snd

lemma hY₃_five (M : Masses) (e : ℝ) : HPoly 5 (fun v : Sphere => hY₃ M e v.2.2 v.1) :=
  (hA₃_four M e).Y (D₃_four M) phase_one.fst.snd.snd phase_one.snd.snd.snd


end ThreeBody.Space
