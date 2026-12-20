import AspectSection

/-! The quotient after cancellation is still a polynomial over the constants. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] {g : ℝ →+* E} {D : E → E}
  {z w a b s t x y u v : E} {m : Data} {K : Subring E}
open _root_.Three.Stretch


lemma lead_joint (d : Delta g D) (m : Data) (k : Umbilic.Rigid g a)
    (e : Umbilic.Rigid g s) (q : Umbilic.Rigid g t) :
    Joint d.law.ker u v (leading m g a s t u) (leading m g a s t v) := by
  have c (a : ℝ) : Joint d.law.ker u v (g a) (g a) := Joint.const (d.fixed a)
  have one : Joint d.law.ker u v 1 1 := Joint.const d.law.ker.one_mem
  have two : Joint d.law.ker u v 2 2 := Joint.const (by
    change D 2=0
    simpa only [map_ofNat] using d.fixed 2)
  have i : Joint d.law.ker u v u v := Joint.pair
  have b : Joint d.law.ker u v (size2 m g u 1) (size2 m g v 1) :=
    (((c _).mul (power i 2)).add ((c _).mul (power one 2))).add (c _)
  have j : Joint d.law.ker u v (gap m g u) (gap m g v) :=
    b.mul (subtract one (power i 3))
  have l : Joint d.law.ker u v (regular m g a u) (regular m g a v) :=
    (c _).mul ((i.mul b).add ((two.mul (Joint.const (a:=a) (k D d))).mul
      ((c _).add (((c _).add (c _)).mul i))))
  have f := (c m.m₁).mul j
  exact subtract ((Joint.const (a:=s) (e D d)).mul (power
    (((power i 2).mul l).add (((c m.m₁).add (c m.m₂)).mul j)) 2))
    ((Joint.const (a:=t) (q D d)).mul (((power f 2).add
      ((power i 2).mul (power l 2))).add (((power i 2).mul f).mul l)))

end
end Three.Aspect
