module

public import ThreeBody.SpatialAliasAdmissible

/-! # Two ordinary launches with indistinguishable first collisions and different futures -/
@[expose] public section
noncomputable section
open ThreeBody.Release
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Impact

open BoundedPair (Outcome)
open Inertia

variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}
  {t s a b c r : ℝ} {n : ℕ}

open Congruence
open Ejection.Cycle (labels masses)
variable {p : ℝ → ℝ} {u : ℝ}
open scoped RealInnerProductSpace
open Ejection (jacobi)
open Flyout (outerMass outer_pos)
open BoundedPair (lengthAt)
variable {x y d A B w : E} {e h ι : ℝ}
open Flyout (left right innerMass)
open BoundedPair (binding)
open Axial
open Ejection.Line (pt)
namespace Ambiguous
variable {q v l m z i u' : ℝ}

/-- The two initial value problems have the same gravity, energy and
angular momentum. The first system is collinear. The second hits at
an oblique angle. Both have a permanently escaping spectator. -/
structure Example (M N : Masses) (P V Q W : Triple3) (D F : Set ℝ) (f g : ℝ → Triple3)
    (t : ℝ) (w : E) : Prop where
  one : MaximalFlight M P V D f
  two : MaximalFlight N Q W F g
  first : ∀ u ∈ Ico 0 t, u∈D ∧ Sundman.ordinary (f u)
  other : ∀ u ∈ Ico 0 t, u∈F ∧ Sundman.ordinary (g u)
  gravity : M.G=N.G
  energy : M.energyOf P V=N.energyOf Q W
  spin : spinSquare M P V=0 ∧ spinSquare N Q W=0
  different : ratioOf N < ratioOf M
  axial : Eligible M P V D f t (pt 1)
  sight : Sight N (N.energyOf Q W) F g t w
  tilted : 0 < aspect (jacobi N g t) w ∧ aspect (jacobi N g t) w < 2
  escapes : Outcome D f ∧ Outcome F g
  recurs : Contacts f
  same : Eight (inertiaAt M f) t (inertiaAt N g) t
  distinct : ¬SameOrbit M N P V Q W D F f g
  records : ¬Signal.SameRecord M N D F f g
  ambiguous : ¬EightAlone M P V D f t

lemma spin_zero (H : MaximalFlight M P V D f) (K : MaximalFlight N Q W F g)
    (hp : Ejection.Line.Inline P) (hv : Ejection.Line.Inline V)
    (j : Eligible M P V D f t d) (k : Sight N (N.energyOf Q W) F g t w)
    (he : M.energyOf P V=N.energyOf Q W)
    (ht : Eight (inertiaAt M f) t (inertiaAt N g) t) : spinSquare N Q W=0 := by
  have hj := j.fingerprint H
  have hk := ht.seven.symm.fingerprint (k.fingerprint K)
  have hs := inline_zero M hp hv
  rcases hj.info hk j.moving with hi|⟨_,hb,hc,_⟩
  · exact hi.2.2.1.trans hs
  have hz : Impact.internal M (M.energyOf P V) f t=0 := by linarith only [he,hb]
  rw [hc,hz,hs]
  ring

theorem Pair.launch (data : Pair M N l) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P V Q W D F f g w, Example M N P V Q W D F f g t w := by
  obtain ⟨w,hw,hl,hu,ha,hs⟩ := data.direction
  obtain ⟨a,e,hm,hn⟩ := joint M N
  filter_upwards [Fork.on_line M e (y:=a • point M) (d:=pt 1)
    (apart M) (by norm_num) (by simp [point]) (by simp [point]) (by simp),
    Fork.realize N e (apart N) (a • point N) hw] with t h₁ h₂
  obtain ⟨P,V,D,f,H,hp,hv,he,j,hx,hy,hr⟩ := h₁
  obtain ⟨Q,W,F,g,K,hg,k,hu',hv',hr'⟩ := h₂
  have hi := hm.barrier j hx hy
  have ho := hi.outcome (he ▸ Ejection.journey H) j.here
  have hc := Fork.recurrence H hp hv ho
  have ho' := (hn.barrier k hu' hv').outcome (hg ▸ Ejection.journey K) k.here
  have ht : Eight (inertiaAt M f) t (inertiaAt N g) t := by
    obtain ⟨h₇,h₈⟩ := data.agree hw ha hs a e
    refine ⟨_,_,Fork.reading j hx hy,?_⟩
    rw [h₇,h₈]
    exact Fork.reading k hu' hv'
  have hd : ¬SameOrbit M N P V Q W D F f g := data.distinct j k
  have hk : ¬Signal.SameRecord M N D F f g := fun h =>
    hd (((recurrent_record_iff H K ho hc).mp h).orbit H K (regular_launch H) (regular_launch K))
  rw [←he] at j hi
  rw [←hg] at k
  have ha' := eligible H hp hv j hi
  have he' := he.trans hg.symm
  refine ⟨P,V,Q,W,D,F,f,g,w,H,K,hr,hr',data.sameG.trans data.otherG.symm,he',
    ⟨inline_zero M hp hv,spin_zero H K hp hv ha' k he' ht⟩,data.different,
    ha',k,?_,⟨ho,ho'⟩,hc,ht,hd,hk,excludes K k.here ht hd⟩
  rw [hu']
  exact ⟨hl,hu⟩

end Ambiguous

end ThreeBody.Space.Tidal.LongRange.Impact
