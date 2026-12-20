import LineOrderMap

/-! Independence and addition of the three signed gap forms -/
namespace Three.LineOrder
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex ComplexConjugate
variable {E : Type} [Field E] {c : ℝ →+* E} {a w : ℂ} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ} {x y u v : E} {F : E → E} {m : Data} {h : ℝ}


lemma square_sign (s : Signed σ) (e : Edge) : σ e * σ e = 1 := by
  rcases s.2 e with h|h <;> rw [h] <;> norm_num

lemma coefficient (s : Signed σ) (c : ℝ →+* E) (e) :
    c (σ e) * c (σ e) = 1 := by rw [←map_mul,square_sign s,map_one]

lemma normal_independent (s : Signed σ) (f : Mix ℝ) (i j : I) (d : i ≠ j) :
    LineNormals.independent (normal f σ i) (normal f σ j) := by
  have nz (e) : σ e ≠ 0 := left_ne_zero_of_mul ((square_sign s e).trans_ne one_ne_zero)
  intro b
  have a := congrArg Complex.im b
  simp only [Complex.mul_im,Complex.conj_re,Complex.conj_im,normal] at a
  apply mul_ne_zero (mul_ne_zero (nz (Mix.edge i)) (nz (Mix.edge j))) (f.det i j d)
  linear_combination -a/2

def basic (f : Mix ℝ) (i : I) : ℂ := ⟨f.dir i,f.alt i⟩

lemma undo (s : Signed σ) (f : Mix ℝ) (i : I) :
    (σ (Mix.edge i) : ℂ) * normal f σ i = basic f i := by
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,normal,basic,zero_mul,add_zero,sub_zero,←mul_assoc,square_sign s,one_mul]

lemma relation (s : Signed σ) (f : Mix ℝ) :
    normal f σ 0 + (σ .y : ℂ) * normal f σ 1 = (σ .z : ℂ) * normal f σ 2 := by
  have v : basic f 0 + basic f 1 = basic f 2 := by
    apply Complex.ext
    · rfl
    exact zero_add f.b
  rw [←undo s,←undo s,←undo s] at v
  change (σ .x : ℂ) * _ + (σ .y : ℂ) * _ = (σ .z : ℂ) * _ at v
  rwa [s.1,Complex.ofReal_one,one_mul] at v

end
end Three.LineOrder
