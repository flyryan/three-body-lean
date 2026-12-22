import TiltCount

/-! With two position equations there is no allowance for a linear
velocity constraint independent of the fixed angular equations.
The analogue of the height-five barrier uses the projected count. -/
namespace Three.RealPhase.Data.Tilt
noncomputable section
open Restriction Symmetry MvPolynomial

variable {P : Ideal Phase} {m : Data} {h : ℝ} {ℓ : V ℝ}

structure Narrow (m : Data) (h : ℝ) (ℓ : V ℝ) (P : Ideal Phase) : Prop where
  prime : P.IsPrime
  height : P.height≤6
  joint : m.joint h ℓ≤P
  tri : ∃ i, normalXY i∉P
  extra : 2≤(projection P).height

lemma barrier (k : Narrow m h ℓ P) {B} (b : B∈P) {D Z : Phase → Phase}
    (d : Law D) (z : Law Z) (df : ∀ c : domain, D (C c)=0)
    (zf : ∀ c : domain, Z (C c)=0)
    (db : D B∉P) (zb : Z B=0)
    (dl : ∀ i, D (m.errL ℓ i)∈P)
    (zl : ∀ i, Z (m.errL ℓ i)∈P)
    (dd : ∀ i, D (D (m.errL ℓ i))=0)
    (zd : ∀ i, Z (D (m.errL ℓ i))=0)
    (zz : ∀ i, Z (Z (m.errL ℓ i))=0) :
    Z (Z (m.H-sc h))∈P := by
  by_contra t
  obtain ⟨a,l⟩ := joint_le.mp k.joint
  have r : core z P<P := by
    by_cases u : Z (m.H-sc h)∈P
    · exact proper_core z u t
    exact proper_core z a u
  have u := core_prime sc z k.prime
  have w : core d (core z P)<core z P :=
    proper_core d (core_fixed z zb b) (fun g => db (r.le g))
  have v := core_prime sc d u
  have t₁ := rank_step k.prime u r (n:=5) (by norm_num;exact k.height)
  have t₂ := rank_step u v w (n:=4) (by norm_num;exact t₁)
  have e : ∀ i, m.errL ℓ i∈core d (core z P) := fun i =>
    core_once d (core_once z (l i) (zl i) (zz i)) (core_fixed z (zd i) (dl i)) (dd i)
  obtain ⟨i,n⟩ := k.tri
  have f : projection P ≤ projection (core d (core z P)) :=
    fun F g => core_fixed d (df (pos F)) (core_fixed z (zf (pos F)) g)
  have y := angular (len:=1) v (by norm_num;exact t₂) e
    ⟨i,fun t => n (r.le (w.le t))⟩
  have g := k.extra.trans ((Ideal.height_mono f).trans y)
  norm_num at g

end
end Three.RealPhase.Data.Tilt
