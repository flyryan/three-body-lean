module

public import Chords.Long

/-! At multiplier two the corner transition has order six. -/
@[expose] public section
noncomputable section
namespace Chords
open Four Tilt Finset
open scoped Matrix
variable {F ι : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Fintype ι] [Roots F] {D : Derivation ℤ F F} {q : Row ι F}
  {x y m z : ι → F} {a b c d e f i j k l : ι} {r t : F}

def rev (x : ι→F) (i) := 2-x i

namespace Fan
variable (p : Fan D q a b c d e x y 2) (S : SystemOn D q m)
include p S

theorem spin : ∃ f, x f=2 ∧ y f=2 ∧ Fan D q d a b f c y (offset x y 2) 2 := by
  obtain ⟨f,v,w,g⟩ := p.extend S
  exact ⟨f,by linarith,v,g.flip⟩

theorem half :
    ∃ f, x f=2 ∧ y f=2 ∧ Fan D q e f d c a (rev x) (rev y) 2 := by
  obtain ⟨f,v,w,h⟩ := p.spin S
  obtain ⟨e',r,s,h'⟩ := h.spin S
  have u : e'=e := by
    apply p.west.corner.ii S.run.apart
    · rw [p.east.dy]
      rw [offset,r] at s;linarith
    exact r.trans p.east.dx.symm
  subst e'
  rw [show offset y (offset x y 2) 2=rev x from by funext j;unfold offset rev;ring] at h'
  obtain ⟨c',r',s',h''⟩ := h'.spin S
  have k : c'=c := by
    rw [offset] at r'
    rw [rev] at s'
    apply p.west.corner.ii S.run.apart
    · rw [p.west.corner.cx];linarith
    rw [p.west.corner.cy];linarith
  subst c'
  rw [show offset (offset x y 2) (rev x) 2=rev y from by funext j;unfold offset rev;ring] at h''
  exact ⟨f,v,w,h''⟩

theorem cut (i : ι) : i=a ∨ i=b ∨ i=c ∨ 1≤x i ∧ 1≤y i := by
  by_contra! k
  rcases p.range S k.1 k.2.1 k.2.2.1 with g|g
  · exact not_lt.mpr g.2 (k.2.2.2 g.1)
  linarith [g.1]

end Fan
end Chords
