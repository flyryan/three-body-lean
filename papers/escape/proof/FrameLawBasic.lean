import FrameScaleFinal

/-! Scalars determined infinitesimally by positions. -/
namespace Three.FrameLaw
noncomputable section
open Umbilic
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {g : ℝ →+* K} {x C s c z r a b w : K} {X Y T D : K → K}
  {Q t P B : Idx → K}


def base (g : ℝ →+* K) (Q : Idx → K) : Subfield K where
  carrier := {w | ∀ D, Delta g D → D ∘ Q=0 → D w=0}
  zero_mem' := fun _ d _ => d.law.zero
  one_mem' := fun _ d _ => d.law.one
  add_mem' := by
    intro a b y z D d f
    rw [d.law.add,y D d f,z D d f,add_zero]
  mul_mem' := by
    intro a b y z D d f
    rw [prodD d.law,y D d f,z D d f,mul_zero,zero_mul,add_zero]
  neg_mem' := by
    intro a y D d f
    rw [d.law.neg,y D d f,neg_zero]
  inv_mem' := fun _ y D d f => killInv d.law (y D d f)

def Basic {ι : Type} (g : ℝ →+* K) (Q : Idx → K) (v : ι → K) :=
  ∀ D, Delta g D → D ∘ Q=0 → D ∘ v=0

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma Basic.at_mem {ι : Type} {v : ι → K} (d : Basic g Q v) (i : ι) :
    v i ∈ base g Q := fun D k f => congrFun (d D k f) i

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma Basic.self (g : ℝ →+* K) (Q : Idx → K) : Basic g Q Q := fun _ _ e => e

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma lift (d : Delta g D) (u : Delta g X) (v : Delta g Y)
    (e : ∀ i, D (Q i)=a*X (Q i)+b*Y (Q i)) (k : w∈base g Q) :
    D w=a*X w+b*Y w := by
  have h := d.sub (u.scale a) |>.sub (v.scale b)
  have j : (fun l => (D l-a*X l)-b*Y l) ∘ Q=0 := by
    funext i
    change (D (Q i)-a*X (Q i))-b*Y (Q i)=0
    rw [e]
    ring
  have q := k _ h j
  change D w-a*X w-b*Y w=0 at q
  linear_combination q

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma rate (d : Delta g D) (u : Basic g Q (D ∘ Q)) (q : w∈base g Q) :
    D w∈base g Q := by
  intro Z z f
  have b : bracket Z D ∘ Q=0 := by
    funext i
    change Z (D (Q i))-D (Z (Q i))=0
    rw [show Z (Q i)=0 from congrFun f i,d.law.zero,sub_zero]
    exact congrFun (u Z z f) i
  have k := q _ (z.br d) b
  rw [bracket,q Z z f,d.law.zero,sub_zero] at k
  exact k

end
end Three.FrameLaw
