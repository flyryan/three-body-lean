module

public import ThreeBody.SpaceFactors

/-! # Only degrees eight and ten occur in the spatial sphere field -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

lemma numerator_six (M : Masses) (e : ℝ) :
    HPoly 6 (fun v : Sphere => numerator M e v.2.2 v.1) := by
  have a := phase_one.fst.fst.tangent phase_one.snd.fst (X₁_five M) (hY₁_five M e)
  have b := phase_one.fst.snd.fst.tangent phase_one.snd.snd.fst (X₂_five M) (hY₂_five M e)
  have c := phase_one.fst.snd.snd.tangent phase_one.snd.snd.snd (X₃_five M) (hY₃_five M e)
  exact (a.add b).add c

lemma poly_seven (M : Masses) (e : ℝ) :
    HPoly 7 (fun v : Sphere => poly M e v.2.2 v.1) := by
  have Xs := R_two.smul ((X₁_five M).prod ((X₂_five M).prod (X₃_five M)))
  have q := numerator_six M e
  have a := (R_two.smul (hY₁_five M e)).sub ((phase_one.fst.fst.cotangent q).scale 2)
  have b := (R_two.smul (hY₂_five M e)).sub ((phase_one.fst.snd.fst.cotangent q).scale 2)
  have c := (R_two.smul (hY₃_five M e)).sub ((phase_one.fst.snd.snd.cotangent q).scale 2)
  exact Xs.prod (a.prod (b.prod c))

lemma n_eight (M : Masses) (e : ℝ) : HPoly 8 (n M e) := height_one.smul (poly_seven M e)
lemma ell_eight : HPoly 8 ell := R_two.mul vol_six

lemma HPoly.dot {d m : ℕ} {f g : Sphere → Phase} (hf : HPoly d f) (hg : HPoly m g) :
    HPoly (d+m) (fun v => Space.dot (f v) (g v)) :=
  (((((hf.fst.fst.inner hg.fst.fst).add (hf.fst.snd.fst.inner hg.fst.snd.fst)).add
    (hf.fst.snd.snd.inner hg.fst.snd.snd)).add
    (hf.snd.fst.inner hg.snd.fst)).add
    (hf.snd.snd.fst.inner hg.snd.snd.fst)).add (hf.snd.snd.snd.inner hg.snd.snd.snd)

lemma chi_nine (M : Masses) (e : ℝ) : HPoly 9 (chi M e) :=
  (phase_one.dot (n_eight M e)).add (time_one.mul ell_eight)

def outerPart (M : Masses) (e : ℝ) (v : Sphere) : Sphere := (n M e v,ell v,0)
def normalPart (M : Masses) (e : ℝ) (v : Sphere) : Sphere := (-chi M e v) • v

lemma outer_eight (M : Masses) (e : ℝ) : HPoly 8 (outerPart M e) :=
  (n_eight M e).prod (ell_eight.prod (HPoly.zero 8))

lemma normal_ten (M : Masses) (e : ℝ) : HPoly 10 (normalPart M e) := by
  have h : HPoly 9 (fun v => -chi M e v) := by
    simpa only [neg_one_mul] using (chi_nine M e).left (-1)
  exact h.smul (HPoly.identity Sphere)

lemma sphere_split (M : Masses) (e : ℝ) (v : Sphere) :
    sphereField M e v = outerPart M e v + normalPart M e v := by
  apply Prod.ext
  · change n M e v - _ = n M e v + (-chi M e v) • v.1
    rw [neg_smul,sub_eq_add_neg]
  apply Prod.ext
  · change ell v - _ = ell v + -chi M e v * v.2.1
    ring
  change -chi M e v * v.2.2 = 0 + -chi M e v * v.2.2
  rw [zero_add]

theorem sphere_decomposition (M : Masses) (e : ℝ) :
    ∃ (A : Sphere [×8]→L[ℝ] Sphere) (B : Sphere [×10]→L[ℝ] Sphere),
      ∀ v : Sphere, sphereField M e v = A (fun _ => v) + B (fun _ => v) := by
  obtain ⟨A,hA⟩ := outer_eight M e
  obtain ⟨B,hB⟩ := normal_ten M e
  exact ⟨A,B,fun v => by rw [hA,hB,sphere_split]⟩

end ThreeBody.Space
