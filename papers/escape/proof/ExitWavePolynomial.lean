import ExitWaveList

/-! Write the impulse and the negative response in the twelve variables. -/
namespace Three.ExitWave
noncomputable section
open RealPhase ExitAlphabet ExitFour MvPolynomial
variable {v q w Y : Point} {m : Data} {i j l : Edge} {s t δ g : ℝ} {ε : Edge → ℝ} {p : ListData} {L : Observe}


def first (p : ListData) (L : Observe) : Expr :=
  tri fun i=>X (i,0)*C (L (p.a i))+X (i,1)*C (L (p.b i))

def second (p : ListData) (L : Observe) : Expr :=
  -(tri fun i=>X (i,1)*first p (L.comp (p.d i))+
    X (i,2)*first p (L.comp (p.e i))+X (i,3)*first p (L.comp (p.f i)))

lemma read_first (p : ListData) (L : Observe) (r a : Edge → ℝ) (s : ℝ) :
    run ExitAlong.idR s r a (first p L)=L (step p (input ExitAlong.idR s r a)) := by
  simp only [first,tri,step,map_add,map_mul,run_X,run_C,ExitAlong.idR,RingHom.id_apply,
    map_smul,smul_eq_mul]

lemma read_second (p : ListData) (L : Observe) (r a : Edge → ℝ) (s : ℝ) :
    run ExitAlong.idR s r a (second p L)=
      -L (change p (input ExitAlong.idR s r a) (step p (input ExitAlong.idR s r a))) := by
  simp only [second,tri,change,map_add,map_neg,map_mul,run_X,read_first,map_smul,smul_eq_mul,
    LinearMap.comp_apply]

end
end Three.ExitWave
