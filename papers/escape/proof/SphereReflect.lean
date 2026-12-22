import SphereKernel

/-! All mass-orthogonal reflections in the angular kernel preserve the generic equations. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}
  {ι : E →+* L} {t : L} {k : Link (ι.comp g) g} {φ : Phase →+* E}
  {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}


lemma transport (x : Tight φ) (a : m.joint h ℓ≤RingHom.ker φ)
    (o : weight m (φ.comp sc) (φ ∘ velocity) A=0)
    (e : weight m (φ.comp sc) A A≠0)
    (p : spin m (φ.comp sc) (φ ∘ position) A=0)
    (z : weight m (φ.comp sc) W W≠0)
    (b : spin m (φ.comp sc) (φ ∘ position) W=0)
    (l : ∀ r : E, Endpoint (φ.comp sc) ι t r) :
    RingHom.ker φ≤RingHom.ker (insert φ (mirror m (φ.comp sc) (φ ∘ velocity) W)) := by
  obtain ⟨k,i,j⟩ := l 0
  obtain ⟨K,I,J⟩ := l 1
  let H := axisPath ι t A W
  have b₀ : k.vec H A := start i j A W
  have b₁ : K.vec H W := finish I J A W
  have n := k.nz (k.weightMap m b₀ b₀) e
  let U := mirror m (ι.comp (φ.comp sc)) (ι ∘ φ ∘ velocity) H
  have s : k.vec U (φ ∘ velocity) := by
    have h := mapMirror m e (show k.vec (ι ∘ φ ∘ velocity) (φ ∘ velocity) from fun _ => i _) b₀
    rwa [stay o] at h
  have v : K.vec U (mirror m (φ.comp sc) (φ ∘ velocity) W) :=
    mapMirror m z (fun _ => I _) b₁
  have d : Same m (ι.comp φ) U :=
    turned (φ:=ι.comp φ) (pathZero p b ι t) n
  exact (preserve x a d i s).le.trans (keep (φ:=φ) I v)

theorem generic [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h ℓ S φ)
    (n : ¬algebraicRates S) (x : Tight φ)
    (z : W≠0) (b : spin m (φ.comp sc) (φ ∘ position) W=0) :
    RingHom.ker φ≤RingHom.ker (insert φ (mirror m (φ.comp sc) (φ ∘ velocity) W)) := by
  have j : m.joint h ℓ≤RingHom.ker φ := by rw [w.kernel];exact level_below w.level
  obtain ⟨A,d,o,p⟩ := perpendicular w n
  apply parameter (φ.comp sc)
  intro L f ι t u
  exact transport x j o (Oval.positive m (φ.comp sc) d).ne' p
    (Oval.positive m (φ.comp sc) z).ne' b u

end
end Three.Sphere
