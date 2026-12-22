import CircleOrbit

/-! Three bracket identities modulo tangent changes of position. -/
namespace Three.Circle
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E}
  {D F Z J K : E → E} {a b t : E} {Q U A V₁ W X Y R H : Idx → E}
variable {T : E → E}


lemma first (l : Law F) (z : Delta g Z) (e : Z ∘ Q=0)
    (t : Moves g Q W) (h : Moves g Q H) (k : Z ∘ W=a • W+b • H)
    (u : Moves g Q (F ∘ W)) :
    Moves g Q (bracket Z F ∘ W+b • (F ∘ H)) := by
  have v := ((holds z e u).sub ((t.scale (F a)).add (u.scale a))).sub (h.scale (F b))
  rw [vec,k,addV l,coeffV l,coeffV l]
  convert v using 1
  abel

lemma next (z : Delta g Z) (e : Z ∘ Q=0)
    (v : Moves g Q (bracket Z F ∘ W+b • (F ∘ H))) (i : Z ∘ H=W)
    (u : Moves g Q (F ∘ W)) :
    Moves g Q (Z ∘ (bracket Z F ∘ W)+(Z b • (F ∘ H)+b • (bracket Z F ∘ H))) := by
  have p := (holds z e v).sub (u.scale b)
  rw [vec Z F H,i]
  rw [addV z.law,coeffV z.law] at p
  convert p using 1
  rw [smul_sub]
  abel

lemma symmetry (l : Delta g K) (z : Delta g Z) (e : Z ∘ Q=0) (d : K ∘ Q=W)
    (t : Moves g Q W) (h : Moves g Q H) (k : Z ∘ W=a • W+b • H) :
    Moves g Q (Z ∘ (K ∘ W)-(2:E) • (a • (K ∘ W)+b • (K ∘ H))) := by
  have p : Moves g Q (bracket (bracket Z K) K ∘ Q) := ⟨_,(z.br l).br l,rfl⟩
  have u : bracket Z K ∘ Q=Z ∘ W := by rw [vec,d,e,zeroV l.law,sub_zero]
  rw [vec _ K Q,d,u,vec Z K W,k,addV l.law,coeffV l.law,coeffV l.law] at p
  have r := p.add (((t.scale (K a)).add (h.scale (K b))).scale 2)
  convert r using 1
  rw [two_smul,two_smul]
  abel

end
end Three.Circle
