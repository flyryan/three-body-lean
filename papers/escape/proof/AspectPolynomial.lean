import AspectEvaluate

/-! Direct arithmetic proof that the squared-norm test permits substitutions over the constant field. -/
namespace Three.Aspect
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.Round _root_.Three.Torque
variable {E : Type} [Field E] {g : ℝ →+* E} {D : E → E}
  {z w a b s t x y u v : E} {m : Data} {K : Subring E}
open _root_.Three.Stretch


lemma gram_poly (h : Joint K z w u v) (j : Joint K z w s t) (p : Joint K z w a b)
    (l : Joint K z w x y) : Joint K z w (gram u s a x) (gram v t b y) :=
  (((power p 2).mul (power h 2)).add ((power l 2).mul (power j 2))).add
    ((p.mul l).mul (subtract (subtract (Joint.const K.one_mem) (power h 2)) (power j 2)))

lemma test_poly (m : Data) (k : Umbilic.Rigid g a)
    (e : Umbilic.Rigid g s) (q : Umbilic.Rigid g t) :
    Substitutes g (test m g a s t) := by
  intro D d z w u v x y i j
  have c (a : ℝ) : Joint d.law.ker z w (g a) (g a) := Joint.const (d.fixed a)
  have n {b : E} (i : Joint d.law.ker z w b b) : Joint d.law.ker z w (-b) (-b) := by
    simpa only [zero_sub] using subtract (Joint.const d.law.ker.zero_mem) i
  have b : Joint d.law.ker z w (size2 m g u v) (size2 m g x y) :=
    (((c _).mul (power i 2)).add ((c _).mul (power j 2))).add (c _)
  have two : Joint d.law.ker z w 2 2 := Joint.const (by
    change D 2=0
    simpa only [map_ofNat] using d.fixed 2)
  have h : Joint d.law.ker z w (shift2 m g a u v) (shift2 m g a x y) :=
    (two.mul (Joint.const (a:=a) (k D d))).mul ((n (c _)).mul
      (((((c _).mul (power j 3)).mul (power i 2)).add
        (((c _).mul (power i 3)).mul (power j 2))).add ((c _).mul ((power i 3).mul (power j 3)))))
  have l : Joint d.law.ker z w (u^3*v^3) (x^3*y^3) := (power i 3).mul (power j 3)
  have left' : Joint d.law.ker z w (left m g a u v) (left m g a x y) :=
    gram_poly i j ((b.mul (subtract ((n ((c _).add (c _))).mul (power j 3))
      ((c _).mul l))).add h) (b.mul ((c _).mul (subtract (power i 3) l)))
  have right' : Joint d.law.ker z w (right m g a u v) (right m g a x y) :=
    gram_poly i j (b.mul ((c _).mul (subtract (power j 3) l)))
      ((b.mul (subtract ((n ((c _).add (c _))).mul (power i 3)) ((c _).mul l))).add h)
  exact subtract ((Joint.const (a:=s) (e D d)).mul left') ((Joint.const (a:=t) (q D d)).mul right')

end
end Three.Aspect
