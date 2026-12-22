import ExitColumnTwist

/-! Use the other two force columns as an alternating linear test. -/
namespace Three.ExitColumn
noncomputable section
open RealPhase ExitAlphabet ExitFour ExitWave ExitView ExitPlane ExitLine ImpulseGeometry ImpulseSieve 
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {x y z : V ℝ}


def testCol (m : Data) (v : Point) : Edge → Observe
  | .x => observe v (col m v v .y) (col m v v .z)
  | .y => observe v (col m v v .z) (col m v v .x)
  | .z => observe v (col m v v .x) (col m v v .y)

def pick (m : Data) (v : Point) (i : Edge) : Observe :=
  (testCol m v i).comp (twist v)

lemma at_drive (m : Data) (v : Point) (g : ℝ) (i j : Edge) :
    testCol m v i (drive m v g j) =
      if i=j then -wt v g j*det m v else 0 := by
  cases i <;> cases j <;> simp only [testCol,direction,det,vol,weigh,blade] <;>
    split <;> first | contradiction | ring

lemma rotated (h : Scalene v) (m : Data) (g : ℝ) (j : Edge)
    (e : edgeAt v j ⋆₃ x=0) :
    pick m v i (act m v g j x)=
      fraction v j x*(if i=j then -wt v g j*det m v else 0) := by
  rw [pick,LinearMap.comp_apply,twist_act,parallel h e,map_smul,map_smul,smul_eq_mul,
    ←drive,at_drive]

lemma side (h : Scalene v) (m : Data) (g : ℝ) (a : i≠j)
    (e : edgeAt v j ⋆₃ x=0) : pick m v i (act m v g j x)=0 := by
  rw [rotated h m g j e,ite_eq_right a,mul_zero]

lemma survives (h : Scalene v) (m : Data) (n : g≠0)
    (e : edgeAt v i ⋆₃ x=0) (d : (edgeAt v i ×₃ x) ⋆₃ pole v≠0) :
    pick m v i (act m v g i x) ≠0 := by
  rw [rotated h m g i e,ite_eq_left rfl,fraction,dot_cycle]
  exact mul_ne_zero (div_ne_zero d (h.positive i).ne')
    (mul_ne_zero (neg_ne_zero.mpr (weight_ne h n i)) (h.nonsing m))

end
end Three.ExitColumn
