import StreamExists
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Order.Field.Subfield
import Mathlib.Analysis.Real.Sqrt

/-! A faithful generic real position. An ultrafilter containing the
complement of every proper polynomial zero set guarantees algebraic
independence. Distances are ordinary nonnegative real square roots
before passing to the ultrafilter. -/
namespace Three.RealPhase
noncomputable section
open Filter MvPolynomial
abbrev Point := Idx → ℝ

def generic : Filter Point where
  sets := {s | ∃ p : Poly ℝ, p≠0 ∧ ∀ x : Point, eval x p≠0 → x∈s}
  univ_sets := ⟨1,one_ne_zero,fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨p,n,h⟩ l
    exact ⟨p,n,fun x v => l (h x v)⟩
  inter_sets := by
    rintro s t ⟨p,n,h⟩ ⟨q,m,k⟩
    refine ⟨p*q,mul_ne_zero n m,?_⟩
    intro x v
    rw [map_mul] at v
    exact ⟨h x (left_ne_zero_of_mul v),k x (right_ne_zero_of_mul v)⟩

instance nonempty : generic.NeBot := by
  rw [neBot_iff]
  intro e
  have he : ∅∈generic := by rw [e];exact mem_bot
  obtain ⟨p,n,h⟩ := he
  apply n
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  by_contra e
  exact h x e

def U : Ultrafilter Point := Ultrafilter.of generic
abbrev E := Germ (U : Filter Point) ℝ

def realize : (Point → ℝ) →+* E where
  toFun f := ↑f
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_one' := rfl
  map_zero' := rfl

lemma realize_eq {f g : Point → ℝ} :
    realize f=realize g ↔ ∀ᶠ x in (U : Filter Point), f x=g x := Germ.coe_eq

def substitute : Poly ℝ →+* E where
  toFun p := realize (fun x => eval x p)
  map_add' _ _ := realize_eq.mpr (Eventually.of_forall fun _ => map_add _ _ _)
  map_mul' _ _ := realize_eq.mpr (Eventually.of_forall fun _ => map_mul _ _ _)
  map_one' := realize_eq.mpr (Eventually.of_forall fun _ => map_one _)
  map_zero' := realize_eq.mpr (Eventually.of_forall fun _ => map_zero _)

lemma large {p : Poly ℝ} (n : p≠0) : ∀ᶠ x in (U : Filter Point), eval x p≠0 :=
  Ultrafilter.of_le generic (show {x | eval x p≠0}∈generic from ⟨p,n,fun _ h => h⟩)

lemma injective : Function.Injective substitute := by
  intro a b e
  apply sub_eq_zero.mp
  by_contra ne
  have h := realize_eq.mp (show realize (fun x => eval x a)=realize (fun x => eval x b) from e)
  obtain ⟨x,hx,k⟩ := (h.and (large ne)).exists
  exact k (by rw [map_sub,hx,sub_self])

def coords : Edge → V (Poly ℝ)
  | .x => left ℝ
  | .y => right ℝ
  | .z => left ℝ+right ℝ
def edgeAt (p : Point) (e : Edge) := eval p ∘ coords e
def square (e : Edge) := coords e ⋆₃ coords e
def dist (p : Point) (e : Edge) := Real.sqrt (edgeAt p e ⋆₃ edgeAt p e)
def rad (e : Edge) := realize fun x => dist x e

lemma square_at (p : Point) (e : Edge) : eval p (square e)=edgeAt p e ⋆₃ edgeAt p e :=
  map_dot _ _ _
lemma at_x (p : Point) (i) : edgeAt p .x i=p (Sum.inl i) := eval_X _
lemma at_y (p : Point) (i) : edgeAt p .y i=p (Sum.inr i) := eval_X _
lemma at_z (p : Point) : edgeAt p .z=edgeAt p .x+edgeAt p .y := map_addv _ _ _

lemma sq_nonneg (x : V ℝ) : 0≤ x ⋆₃ x :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

lemma dist_sq (p : Point) (e) : dist p e*dist p e=eval p (square e) := by
  rw [square_at,dist,Real.mul_self_sqrt (sq_nonneg _)]
lemma rad_sq (e) : rad e*rad e=substitute (square e) :=
  realize_eq.mpr (Eventually.of_forall fun p => dist_sq p e)
lemma nz_square (e) : square e≠0 := by
  intro z
  have v : Velocity (coords e) := by
    cases e
    · exact vel_left
    · exact vel_right
    · exact vel_sum
  obtain ⟨a,h⟩ := v.onto (unit 0)
  have g := square_at a e
  rw [z,map_zero,edgeAt,h] at g
  simp [unit,dot3] at g

lemma noncol : coords .x ×₃ coords .y≠0 := by
  intro z
  let p : Point := pack (unit 0) (unit 1)
  have h := map_cross (eval p) (coords .x) (coords .y)
  rw [z] at h
  have g := congrFun h 2
  simp [coords,left,right,p,pack,cross,unit] at g

#print axioms injective
end
end Three.RealPhase
