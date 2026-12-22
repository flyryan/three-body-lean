import SpherePath

/-! The prime of the moving reflection equals the initial prime whenever their heights are tight. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}
  {ι : E →+* L} {t : L} {k : Link (ι.comp g) g} {φ : Phase →+* E}
  {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}


def Tight (φ : Phase →+* E) :=
  (RingHom.ker φ).height=(projection (RingHom.ker φ)).height+4 ∧
  ∃ i, normalXY i∉RingHom.ker φ

lemma tight (w : Ruler.At m h ℓ S φ) (a : ∃ r∈S, area r≠0)
    (v : (cartEquations S).height=(positionEquations S).height+4) :
    Tight φ := by
  rw [cartesian_count w.valid,Tilt.proj_eq w.valid] at v
  rw [Tight,w.kernel]
  exact ⟨v,Freedom.tri w.level a⟩

lemma keep (i : ∀ e, k.rel (ι e) e) (w : k.vec u U) :
    RingHom.ker (insert (ι.comp φ) u)≤RingHom.ker (insert φ U) := by
  intro p e
  exact k.vanish (Sphere.read (φ:=ι.comp φ) (ψ:=φ) w (fun t => i _) p) e

lemma preserve (x : Tight φ) (a : m.joint h ℓ≤RingHom.ker φ)
    (d : Same m (ι.comp φ) u) (i : ∀ e, k.rel (ι e) e) (b : k.vec u (φ ∘ velocity)) :
    RingHom.ker φ=RingHom.ker (insert (ι.comp φ) u) := by
  have l : RingHom.ker φ≤RingHom.ker (ι.comp φ) := by
    intro p z
    rw [RingHom.mem_ker,RingHom.comp_apply,RingHom.mem_ker.mp z,map_zero]
  have y := keep (φ:=φ) i b
  rw [initial] at y
  refine minimal x.1 (RingHom.ker_isPrime _) (RingHom.ker_isPrime _) y
    (d.transfer (a.trans l)) x.2 ?_
  intro p e
  change insert (ι.comp φ) u (MvPolynomial.C (RealPhase.pos p))=0
  rw [base]
  exact l e

end
end Three.Sphere
