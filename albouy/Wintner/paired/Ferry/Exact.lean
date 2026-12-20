module

public import Ferry.Survey

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
def remnant (X A Y C Z U : V ℝ) (a : ℝ) :=
  U - a • fit X Y Z A C

def rem (X A B Y C F Z D E : V ℝ) (a : ℝ) :=
  E - a^2 • fit X Y Z B F - (3*a) • fit X Y D A C

lemma cancel (D : V ℝ) (e : X ⨯₃ Y ≠ 0) (g : (X ⨯₃ Y) ⬝ᵥ D=0) :
    fit X Y D (A-X) (C-Y) = fit X Y D A C-D := by
  rw [fit_sub,project e g]

lemma shift (A C D : V ℝ) (nz : X ⨯₃ Y≠0) (o : (X ⨯₃ Y) ⬝ᵥ D=0) :
    D ⨯₃ fit X Y D (A-X) (C-Y) = D ⨯₃ fit X Y D A C := by
  rw [cancel _ nz o,map_sub,cross_self,sub_zero]

lemma raw (e : X ⨯₃ Y≠0)
    (k : lineRule X (a • A) (a^2 • B) Y (a • C) (a^2 • F) Z U W) :
    let D:=remnant X A Y C Z U a
    c • (Z ⨯₃ U) = (c*a) • (Z ⨯₃ fit X Y Z (A-X) (C-Y))
      - D ⨯₃ rem X (A-X) B Y (C-Y) F Z D (W-(-c) • Z) a := by
  obtain ⟨o,n,h⟩:=k
  simp only [fit_scale] at n h
  let T:=fit X Y Z A C
  let D:=U-a • T
  change (X ⨯₃ Y) ⬝ᵥ D=0 at n
  change D ⨯₃ (W-a^2 • fit X Y Z B F -
    (3:ℝ) • (a • fit X Y D A C)) = 0 at h
  rw [smul_smul] at h
  have d : D ⨯₃ rem X (A-X) B Y (C-Y) F Z D (W-(-c) • Z) a =
      (-c) • (Z ⨯₃ U - a • (Z ⨯₃ T)) := by
    have w : D ⨯₃ Z = - (Z ⨯₃ U - a • (Z ⨯₃ T)) := by
      rw [←cross_anticomm Z D]
      simp only [D,map_sub,map_smul]
    rw [rem,map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,
      shift A C D e n,w]
    rw [map_sub,map_sub,map_smul,map_smul] at h
    rw [smul_neg,sub_neg_eq_add,add_sub_right_comm,add_sub_right_comm,h,zero_add]
  rw [cancel Z e o,map_sub,cross_self,sub_zero]
  change c • (Z ⨯₃ U)=(c*a) • (Z ⨯₃ T) -
    D ⨯₃ rem X (A-X) B Y (C-Y) F Z D (W-(-c) • Z) a
  rw [d]
  ext i
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  ring

end Ferry
