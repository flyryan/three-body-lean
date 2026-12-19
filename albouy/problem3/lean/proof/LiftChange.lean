import RealAlgebra
import Mathlib.Algebra.DualNumber

/-! Construct the symmetry derivations directly on the real phase algebra.
Use a map to the dual numbers and the universal property of the cover. -/
namespace Three.RealPhase
noncomputable section
open TrivSqZeroExt
namespace Lift

variable {A : Type} [CommRing A]

def jet (a b : A) : DualNumber A := (a,b)
lemma mul (a b c d : A) : jet a b * jet c d=jet (a*c) (a*d+b*c) := rfl
lemma add (a b c d : A) : jet a b + jet c d=jet (a+c) (b+d) := rfl

def coeff {δ : ℝ → ℝ} (d : Law δ) : ℝ →+* DualNumber Phase where
  toFun a := jet (sc a) (sc (δ a))
  map_zero' := by rw [d.zero,map_zero];rfl
  map_one' := by rw [d.one,map_zero,map_one];rfl
  map_add' a b := by rw [d.add,map_add,map_add,add]
  map_mul' a b := by
    rw [prodD d,map_add,map_mul,map_mul,map_mul,mul,add_comm (sc (δ a)*_)]

lemma side_jet (q v : Idx → A) (e i) :
    sides (fun j => jet (q j) (v j)) e i=jet (sides q e i) (sides v e i) := by
  cases e <;> rfl

lemma dot_jet (q v : V A) :
    (fun j => jet (q j) (v j)) ⋆₃ (fun j => jet (q j) (v j)) =
    jet (q ⋆₃ q) (2*(q ⋆₃ v)) := by
  unfold dot3
  simp only [mul,add]
  congr 1;ring

def first : DualNumber A →+* A := (fstHom A A A).toRingHom

lemma from_dual (f : A →+* DualNumber A) (eq : first.comp f=RingHom.id A) :
    Law (fun x => (f x).snd) := by
  have e (a) : (f a).fst=a := DFunLike.congr_fun eq a
  constructor
  · intro a b;rw [map_add];rfl
  · intro a b
    rw [map_mul]
    change (f a).fst*(f b).snd+(f a).snd*(f b).fst=(f a).snd*b+a*(f b).snd
    rw [e,e,add_comm]

end Lift

structure Action (δ : ℝ → ℝ) (q v : Idx → Phase) (r : Edge → Phase) (D : Phase → Phase) :
    Prop where
  law : Law D
  real (b) : D (sc b)=sc (δ b)
  coord (i) : D (position i)=q i
  speed (i) : D (velocity i)=v i
  root (e) : D (rootVar e)=r e

open Lift
theorem realize_action {δ : ℝ → ℝ} (d : Law δ) (q v : Idx → Phase) (r : Edge → Phase)
    (s : ∀ e, rootVar e*r e=edgeP e ⋆₃ sides q e) : ∃ D, Action δ q v r D := by
  let a := fun i => jet (position i) (q i)
  let b := fun i => jet (velocity i) (v i)
  let l := fun e => jet (rootVar e) (r e)
  have u (e) : IsUnit (l e) := (isUnit_iff_isUnit_fst (x:=l e)).mpr (root_unit e)
  have w (e) : l e*l e=sides a e ⋆₃ sides a e := by
    have k : sides a e=fun j => jet (edgeP e j) (sides q e j) := by
      rw [←position_edge];exact funext (side_jet position q e)
    unfold l
    rw [k,dot_jet,←s,Lift.mul,root_square]
    congr 1;ring
  obtain ⟨f,i,j,k,g⟩ := extend (Lift.coeff d) a b l u w
  have e : Lift.first.comp f=RingHom.id Phase := by
    apply whole_ext
    · intro t;rw [RingHom.comp_apply,i];rfl
    · intro t;rw [RingHom.comp_apply,j];rfl
    · intro t;rw [RingHom.comp_apply,k];rfl
    · intro t;rw [RingHom.comp_apply,g];rfl
  exact ⟨_,Lift.from_dual f e,fun t => congrArg TrivSqZeroExt.snd (i t),
    fun t => congrArg TrivSqZeroExt.snd (j t),fun t => congrArg TrivSqZeroExt.snd (k t),
    fun t => congrArg TrivSqZeroExt.snd (g t)⟩

#print axioms realize_action
end
end Three.RealPhase
