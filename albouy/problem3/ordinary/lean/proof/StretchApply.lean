import StretchMoves

/-! The independent first-order changes imply both full scaling laws. The first scaling is by a ground scalar so that the second derivation fixes it. -/
namespace Three.Stretch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic
variable {E : Type} [Field E] {c : ℝ →+* E} {D F : E → E} {q u v : Idx → E}
  {t : Edge}


def resize (t : Edge) (q : Idx → E) (a b : E) := arrange t (a • B t q) (b • Axial.H t q)

variable [CharZero E]
lemma Split.second (a : Split t q D F) (f : Law F) :
    F ∘ F ∘ q=F ∘ q := by
  apply unique (t:=t)
  · rw [←diffB f,←diffB f,a.2.2.1,dif_zero f]
  rw [←diffH f,←diffH f,a.2.2.2,a.2.2.2]

lemma Split.cross (a : Split t q D F) (d : Law D) (f : Law F) :
    F ∘ D ∘ q=0 := by
  apply determines t
  rintro (_|_)
  · change B t (F ∘ D ∘ q)=0
    rw [←diffB f,←diffB d,a.1,a.2.2.1]
  change Axial.H t (F ∘ D ∘ q)=0
  rw [←diffH f,←diffH d,a.2.1,dif_zero f]

lemma Split.both (a : Split t q D F) (d : Law D) (f : Law F) (u w : E) :
    resize t q u w=q+(u-1) • (D ∘ q)+(w-1) • (F ∘ q) := by
  have z := base_alt t (u • B t q) (w • Axial.H t q)
  have x (j) : Axial.axis t j (q+(u-1) • (D ∘ q)+(w-1) • (F ∘ q))=
      Axial.axis t j q+(u-1) • (D ∘ Axial.axis t j q)+(w-1) • (F ∘ Axial.axis t j q) := by
    rw [Axial.add,Axial.add,Axial.scale,Axial.scale,diff d,diff f]
  have p (b : V E) (s : E) : b+(s-1) • b=s • b := by rw [sub_smul,one_smul,add_sub_cancel]
  apply unique (t:=t)
  · refine z.1.trans (Eq.trans ?_ (x false).symm)
    change u • B t q=B t q+(u-1) • (D ∘ B t q)+(w-1) • (F ∘ B t q)
    rw [a.1,a.2.2.1,smul_zero,add_zero,p]
  refine z.2.trans (Eq.trans ?_ (x true).symm)
  change w • Axial.H t q=Axial.H t q+(u-1) • (D ∘ Axial.H t q)+(w-1) • (F ∘ Axial.H t q)
  rw [a.2.1,a.2.2.2,smul_zero,add_zero,p]

open MvPolynomial
theorem Moves.lift (g : Moves c t q) {p : R} (k : eval₂ c q p=0) (a : ℝ) (b : E) :
    eval₂ c (resize t q (c a) b) p=0 := by
  obtain ⟨D,F,d,f,s⟩ := g.split
  have v := eigen d (s.twice d.law) k (c a)
  have n : F (c a-1)=0 := by rw [f.law.sub,f.fixed,f.law.one,sub_zero]
  have u : F ∘ (q+(c a-1) • (D ∘ q))=F ∘ q := by
    funext i
    change F (q i+(c a-1)*D (q i))=F (q i)
    rw [f.law.add,prodD f.law,n,show F (D (q i))=0 from congrFun (s.cross d.law f.law) i,
      mul_zero,zero_mul,zero_add,add_zero]
  have z := eigen f (p:=p) (by rw [u,s.second f.law]) v b
  rwa [u,←s.both d.law f.law] at z

end
end Three.Stretch
