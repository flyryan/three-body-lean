import ExitRateCubic

/-! A time-dependent transverse measurement with one surviving free logarithm. -/
namespace Three.ExitRate
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitForce 
variable {E : Type} [Field E] [CharZero E] {s x y z r u v w a b c d : E} {D W : E → E} {k : ℝ →+* E}


omit [CharZero E] in
lemma rigid.scale (l : Law D) (k : D x=0) (q : rigid D s (D y)) :
    rigid D s (D (x*y)) := by
  rw [prodD l,k,zero_mul,zero_add]
  exact (constants s k).mul q

theorem flexible (l : Law D) (t : D s=1)
    (a₀ : rigid D s (D a)) (b₀ : rigid D s (D b))
    (c₀ : rigid D s (D c)) (d₀ : rigid D s (D d))
    (e : ¬rigid D s a) :
    ∃ W, variation D s W ∧ W (s^3*a+s^2*b+s*c+d)≠0 := by
  by_contra! w
  exact e (leading l t a₀ b₀ c₀ d₀ w)

theorem force {A B C L P Q M N U V X Y : ℝ}
    (l : Law D) (t : D s=1) (t₀ : ∀ a,D (k a)=0)
    (p : Forces k D s r x y a A B C L P Q M N U V X Y)
    (a₀ : rigid D s (D a)) (b₀ : rigid D s (D b))
    (c₀ : rigid D s (D c)) (d₀ : rigid D s (D d)) :
    ∃ W, variation D s W ∧ W (s^3*a+s^2*b+s*c+d)≠0 := by
  obtain ⟨W,u,w,v,g⟩:=p.free l t t₀
  exact flexible l t a₀ b₀ c₀ d₀ (fun h=>one_ne_zero (g.symm.trans (h W ⟨u,w,v⟩)))

end
end Three.ExitRate
