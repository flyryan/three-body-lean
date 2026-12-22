import RatioLaunchIff

/-! No algebraicity, prime ideal or common plane is needed for a family of planar launches. -/
namespace Three.RatioLaunch
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler RatioEuler
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ} {k : ℝ} {z : Snapshot}


def Planar (r : Snapshot) := ∃ n : V ℝ, n≠0 ∧ RealPhase.Data.Frame.inPlane n r

theorem preserved (b : ∀ r∈S,m.Valid r) (d : m.Persists S)
    (ha : 0<a) (e : a≠1) (g : ∀ r∈S,shape t a r) :
    ∀ r∈S,Planar r → LineLaunch.test m r := by
  intro r i f
  obtain ⟨n,nz,pl⟩:=f
  obtain ⟨J,q,w,j,x₁,x₂,c⟩:=m.local_existence (b _ i)
  have k : (q 0,w 0)=r:=Prod.ext x₁ x₂
  rw [←k] at i pl ⊢
  exact RatioEuler.plane c j nz pl ha e (fun _ h=>g _ (d c j h i))

theorem preserved_zero (b : ∀ r∈S,m.Valid r) (d : m.Persists S)
    (ha : 0<a) (e : a≠1) (g : ∀ r∈S,shape t a r) :
    ∀ r∈S,m.angular r.1 r.2=0 → LineLaunch.test m r :=
  fun r i j=>preserved b d ha e g _ i
    (Trace.state_plane (m:=m) (r:=r) (h:=m.energy r.1 r.2) ⟨b r i,rfl,j⟩)

end
end Three.RatioLaunch
