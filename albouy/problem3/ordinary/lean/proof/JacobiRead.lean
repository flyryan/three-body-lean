import JacobiDependent

/-! An actual pair of consecutive displacements defines the Jacobi system.
The two velocities are transformed by the same linear map. -/
namespace Three.Jacobi
noncomputable section
open Umbilic RealPhase RealPhase.Fibre
variable {E : Type} [Field E] {m : Data} {φ : Phase →+* E} {h : ℝ} {g : Mix E} {F Z : E → E} {s : E}

abbrev X (g : Mix E) (φ : Phase →+* E) := g.L (Fibre.first φ)
abbrev Y (g : Mix E) (φ : Phase →+* E) := g.R (Fibre.first φ) (Fibre.second φ)
abbrev U (g : Mix E) (φ : Phase →+* E) := g.L (speed₁ φ)
abbrev W (g : Mix E) (φ : Phase →+* E) := g.R (speed₁ φ) (speed₂ φ)
def radius (φ : Phase →+* E) (i) := φ (rootVar (Mix.edge i))

def read (g : Mix E) (m : Data) (h : ℝ) (φ : Phase →+* E) (s : E) : System E :=
  ⟨m,h,scalar φ,g,X g φ,Y g φ,s,radius φ⟩

theorem root [LinearOrder E] [IsStrictOrderedRing E] (r : Roots E) (g : Mix E)
    (t : Fibre.first φ ×₃ Fibre.second φ≠0) : ∃ s, Area (X g φ) (Y g φ) s := by
  have b : X g φ ×₃ Y g φ≠0 := by
    intro e
    apply t
    have v : (g.a • X g φ) ×₃ (g.c • X g φ+g.b • Y g φ)=0 := by
      rw [scaled_cross,cross_sum,cross_scaled,cross_scaled,cross_self,e]
      simp
    simpa only [X,Y,g.left,g.right] using v
  have a := Umbilic.pos b
  obtain ⟨s,l⟩ := r _ a
  exact ⟨s,fun h => a.ne' (by rw [←l,h,mul_zero]),l⟩

lemma edges (g : Mix E) (m : Data) (h : ℝ) (φ : Phase →+* E) (s : E) (i) :
    (read g m h φ s).r i ^ 2=(read g m h φ s).side i ⋆₃ (read g m h φ s).side i := by
  let e := Mix.edge i
  have p : (read g m h φ s).side i=φ ∘ edgeP e := (g.edge_split φ i).symm
  rw [p,←map_dot,←root_square,map_mul,sq];rfl

structure Source (g : Mix E) (m : Data) (h : ℝ) (φ : Phase →+* E) (F : E → E) : Prop
    extends Fibre.Orbit m h φ F, g.Fits m (scalar φ)

namespace Source
variable (o : Source g m h φ F)
include o

theorem rates : F ∘ X g φ=U g φ ∧ F ∘ Y g φ=W g φ := by
  have k := (o.constant o.real).differentiate o.law (Fibre.first φ) (Fibre.second φ)
  rwa [o.first',o.second'] at k

theorem free (z : Law Z) (w : Fibre.Fixes φ Z)
    (n : ¬∀ i, Z (φ (velocity i))=0) :
    Delta (scalar φ) Z ∧ Z ∘ X g φ=0 ∧ Z ∘ Y g φ=0 ∧
    ¬(Z ∘ (F ∘ X g φ)=0 ∧ Z ∘ (F ∘ Y g φ)=0) := by
  obtain ⟨t,x,y⟩ := (fixes_pair z).mp w
  have d := (o.constant t).differentiate z
  have e := d (Fibre.first φ) (Fibre.second φ)
  rw [x,y] at e
  have b := (g.vanish (x:=0) (y:=0)).mpr ⟨rfl,rfl⟩
  refine ⟨⟨z,t⟩,e.1.trans b.1,e.2.trans b.2,?_⟩
  rw [o.rates.1,o.rates.2,U,W,(d (speed₁ φ) (speed₂ φ)).1,(d (speed₁ φ) (speed₂ φ)).2,
    g.vanish,←velocity_pair]
  exact n

end Source

end
end Three.Jacobi
