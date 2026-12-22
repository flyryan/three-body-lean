import OvalShift

/-! Simultaneous evaluation on a conic. Every polynomial in two coordinates reduces to a sum P(x)+yQ(x). -/
namespace Three.Oval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch
variable {E : Type} [Field E] {Z : E → E} {x y u v a c k : E}


variable {K : Subring E} {p q r s : E}

def Pair (K : Subring E) (x y u v p q : E) :=
  ∃ m n h j, Joint K x u m n ∧ Joint K x u h j ∧ p=m+y*h ∧ q=n+v*j

lemma diff {f g : E} (b : Joint K x u p q) (d : Joint K x u f g) :
    Joint K x u (p-f) (q-g) := by
  obtain ⟨a,l,k⟩ := b
  obtain ⟨b,h,j⟩ := d
  exact ⟨a-b,by rw [Polynomial.eval₂_sub,l,h],by rw [Polynomial.eval₂_sub,k,j]⟩

lemma split (e : Joint K x u p q) (z : E) :
    ∃ t, Joint K x z p t ∧ Joint K z u t q := by
  obtain ⟨a,l,k⟩ := e
  exact ⟨_,⟨a,l,rfl⟩,⟨a,rfl,k⟩⟩

lemma pure (j : Joint K x u p q) : Pair K x y u v p q :=
  ⟨p,q,0,0,j,Joint.const K.zero_mem,by ring,by ring⟩

lemma scalar (z : p∈K) : Pair K x y u v p p := pure (Joint.const z)
lemma coord₁ : Pair K x y u v x u := pure Joint.pair
lemma coord₂ : Pair K x y u v y v :=
  ⟨0,0,1,1,Joint.const K.zero_mem,Joint.const K.one_mem,by ring,by ring⟩

lemma Pair.add (f : Pair K x y u v p q) (g : Pair K x y u v r s) :
    Pair K x y u v (p+r) (q+s) := by
  obtain ⟨_,_,_,_,i,j,rfl,rfl⟩ := f
  obtain ⟨_,_,_,_,k,l,rfl,rfl⟩ := g
  exact ⟨_,_,_,_,i.add k,j.add l,by ring,by ring⟩

lemma Pair.mul (b : Joint K x u (y*y) (v*v)) (f : Pair K x y u v p q)
    (g : Pair K x y u v r s) : Pair K x y u v (p*r) (q*s) := by
  obtain ⟨_,_,_,_,i,j,rfl,rfl⟩ := f
  obtain ⟨_,_,_,_,k,l,rfl,rfl⟩ := g
  exact ⟨_,_,_,_,(i.mul k).add (b.mul (j.mul l)),(i.mul l).add (j.mul k),by ring,by ring⟩

lemma remainder (p : a∈K) (q : c∈K) : Joint K x u (a-c*(x*x)) (a-c*(u*u)) :=
  diff (Joint.const p) ((Joint.const q).mul (Joint.pair.mul Joint.pair))

end
end Three.Oval
