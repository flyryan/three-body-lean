import SweepPolar

/-! A real prime cone preserved by rotations about a fixed axis
cannot contain both a nonzero perpendicular vector and a tilted one
unless the cone is all of space. -/
namespace Three.RealPhase.Data.Directions
noncomputable section
open MvPolynomial Restriction
variable {m : Data} {ω : V ℝ} {D : Phase → Phase} {S : Set Snapshot} {r : Snapshot}

theorem perpendicular (a : m.Spin ω D) (v : ∀ r∈S, m.Valid r)
    (p : (equationsOf S).IsPrime) (s : Maintains D (equationsOf S)) (b : planeRelation S)
    (k : r∈S) (n : area r≠0) (u : ω ⋆₃ area r=0) :
    (sc ∘ ω) ⋆₃ normalXY∈equationsOf S := by
  obtain ⟨f,o,t,w,i,l⟩ := available v ⟨r,k⟩ b
  by_contra bad
  let P := equationsOf S
  apply Three.System.into_closed (A:=Phase ⧸ equationsOf S)
  intro E _ _ j inj
  let φ := j.comp (Ideal.Quotient.mk P)
  let : CharZero E := charZero_into (φ.comp sc)
  have h (x) : φ x=0 ↔ x∈P := by
    rw [show φ x=j (Ideal.Quotient.mk P x) from rfl,map_eq_zero_iff j inj]
    exact Ideal.Quotient.eq_zero_iff_mem
  let ψ := observe (relative r)
  have e : RingHom.ker φ≤RingHom.ker ψ :=
    fun _ g => (h _).mp g _ (Set.mem_image_of_mem _ k)
  let q := normalXY ⋆₃ normalXY
  let y := (sc ∘ ω) ⋆₃ normalXY
  have sp : ψ ∘ (sc ∘ ω)=ω := funext fun _ => read_scalar (v _ k) _
  have sq : ψ q≠0 := by
    change observe (relative r) (normalXY ⋆₃ normalXY)≠0
    rw [map_dot,read_area (v _ k)]
    exact (norm_positive n).ne'
  have sy : ψ y=0 := by
    change ψ ((sc ∘ ω) ⋆₃ normalXY)=0
    rw [map_dot,sp,show ψ ∘ normalXY=area r from read_area (v _ k),u]
  obtain ⟨Z,d,c,g⟩ := Sway.separate_at e (read_scalar (v _ k)) (u:=y*y) sq
    (by rw [map_mul,sy,zero_mul]) (by rw [map_mul];exact mul_ne_zero (mt (h _).mp bad) (mt (h _).mp bad))
  let x := φ ∘ normalXY
  let B := φ ∘ (sc ∘ ω)
  let M := φ ∘ (scaled t ∘ grad f)
  have z : Z ∘ B=0 := funext fun _ => c _
  have vol : (x ×₃ (B ×₃ x)) ⋆₃ (Z ∘ x)≠0 := by
    apply volume d z
    · dsimp only [x]
      rw [←map_dot]
      exact fun k => sq (e k)
    · rw [map_mul,map_dot,map_dot] at g
      exact g
  have A : x ⋆₃ M=0 := by
    dsimp only [x,M]
    rw [←map_dot]
    exact (h _).mpr (radial v o w)
  have D' : (B ×₃ x) ⋆₃ M=0 := by
    have l' := orthogonal (φ:=φ) w o (D:=φ ∘ D) (a.change.law.post φ)
      (fun r => by rw [Function.comp_apply,a.const,map_zero]) (fun f r => (h _).mpr (s f r))
    rw [Function.comp_assoc,spin_normal a,map_cross] at l'
    exact l'
  have Z' : (Z ∘ x) ⋆₃ M=0 :=
    orthogonal (φ:=φ) w o (D:=Z ∘ φ) (d.pre φ) c
      (fun f r => by rw [Function.comp_apply,(h _).mpr r,d.zero])
  exact l ((h _).mp (congrFun (perp_zero vol A D' Z') i))
end
end Three.RealPhase.Data.Directions
