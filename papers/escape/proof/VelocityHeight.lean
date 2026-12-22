import VelocityEnergy

/-! A preserved family at prescribed energy and nonzero angular magnitude
whose positions satisfy an extra equation has codimension at least four. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial
variable {E : Type} [Field E] {m : Data} {P : Ideal Phase} {φ : Phase →+* E}
    {b : Idx → domain} {r : Vel E} {h s : ℝ}

lemma slice_rank (ker : ∀ x, φ x=0 ↔ x∈P)
    (nh : ¬ Horizontal P) (nz : ∃ i, C (b i)∉P) (k : cov φ b r=1) :
    2≤(RingHom.ker (slice φ b r)).height := by
  let f : Phase →+* Poly E := MvPolynomial.map (φ.comp C)
  let g : Poly E →+* Poly E := eval₂Hom C (retract φ b r)
  have comp : g.comp f=slice φ b r := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,g,f,map_C,eval₂Hom_C,slice_C]
    · intro i
      simp only [RingHom.comp_apply,g,f,map_X,eval₂Hom_X',slice_X]
  have ki : (⊥:Ideal Phase)<RingHom.ker f := by
    unfold Horizontal at nh
    push Not at nh
    obtain ⟨a,n,h⟩ := nh
    apply bot_lt_iff_ne_bot.mpr
    intro e
    have u : C a∈RingHom.ker f := by
      rw [RingHom.mem_ker]
      simp only [f,map_C,RingHom.comp_apply,(ker _).mpr h,map_zero]
    rw [e,Ideal.mem_bot] at u
    exact n (by simpa using congrArg (MvPolynomial.eval (0:Idx → domain)) u)
  have kj : RingHom.ker f<RingHom.ker (slice φ b r) := by
    apply lt_of_le_not_ge
    · intro x hx
      rw [RingHom.mem_ker] at *
      rw [←comp,RingHom.comp_apply,hx,map_zero]
    · intro e
      have q : f (lin b)=0 := e (show lin b∈RingHom.ker (slice φ b r) from retract_lin k)
      obtain ⟨i,n⟩ := nz
      apply n
      rw [←ker]
      have u := congrArg (MvPolynomial.eval (dvect E i)) q
      cases i <;> simpa [lin,f,dvect] using u
  have fi := RingHom.ker_isPrime f
  have fj := RingHom.ker_isPrime (slice φ b r)
  have ij := Ideal.height_add_one_le_of_lt_of_isPrime ki
  have jk := Ideal.height_add_one_le_of_lt_of_isPrime kj
  have o := (add_le_add_left ij 1).trans jk
  rwa [Ideal.height_bot,zero_add,show (1:ℕ∞)+1=2 by norm_num] at o

lemma slice_rank_four [CharZero E] (ker : ∀ x, φ x=0 ↔ x∈P) (p : P.IsPrime)
    (a : m.H-sc h∈P) (d : m.S-sc s∈P) (l : s≠0)
    (nh : ¬ Horizontal P) (t : lin b∈P) (nz : ∃ i, C (b i)∉P) (k : cov φ b r=1) :
    4≤P.height := by
  let f := slice φ b r
  let I := Ideal.span {f (m.H-sc h)}
  let J := I.comap f
  have w := m.slice_wide k h
  have i : I.IsPrime := (Ideal.span_singleton_prime w.nz).mpr
    (w.prime (m.slice_bound φ b r h))
  have j : J.IsPrime := Ideal.comap_isPrime _ _
  have u : RingHom.ker f<J := by
    apply lt_of_le_not_ge
    · intro x hx
      change f x∈I
      rw [RingHom.mem_ker.mp hx]
      exact I.zero_mem
    · intro sub
      exact w.nz (sub (show m.H-sc h∈J from Ideal.subset_span (Set.mem_singleton _)))
  have v : J<P := by
    apply lt_of_le_not_ge
    · intro x hx
      obtain ⟨y,eq⟩ := Ideal.mem_span_singleton.mp (show f x∈I from hx)
      let e := eval (fun i => φ (X i))
      have g : e.comp f=φ := retract_point ker t r
      rw [←ker,←g,RingHom.comp_apply,eq,map_mul,←RingHom.comp_apply,g,(ker _).mpr a,zero_mul]
    · intro sub
      exact m.slice_no_square k h l (Ideal.mem_span_singleton.mp
        (show f (m.S-sc s)∈I from sub d))
  have fi := RingHom.ker_isPrime f
  have b₃ := (add_le_add_left (slice_rank ker nh nz k) 1).trans
    (Ideal.height_add_one_le_of_lt_of_isPrime u)
  have b₄ := (add_le_add_left b₃ 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime v)
  rwa [show (2:ℕ∞)+1+1=4 by norm_num] at b₄

theorem radial_horizontal (p : P.IsPrime) (ht : P.height≤3)
    (a : m.H-sc h∈P) (d : m.S-sc s∈P) (l : s≠0) (st : m.Invariant P) : Horizontal P := by
  by_contra nh
  let B := Phase ⧸ P
  let E := FractionRing B
  let i := algebraMap B E
  let φ := i.comp (Ideal.Quotient.mk P)
  have inj : Function.Injective i := IsFractionRing.injective B E
  have ker (x) : φ x=0 ↔ x∈P := by
    rw [show φ x=i (Ideal.Quotient.mk P x) from rfl,map_eq_zero_iff i inj]
    exact Ideal.Quotient.eq_zero_iff_mem
  let : CharZero E := ⟨by
    intro x y e
    have g : (φ.comp sc) (x:ℝ)=(φ.comp sc) (y:ℝ) := by rw [map_natCast,map_natCast,e]
    exact Nat.cast_injective (R:=ℝ) ((φ.comp sc).injective g)⟩
  obtain ⟨b,t,nz⟩ := position_equation p st nh
  obtain ⟨r,k⟩ := find_pivot ker nz
  have z := (slice_rank_four ker p a d l nh t nz k).trans ht
  norm_num at z
#print axioms radial_horizontal
end
end Three.RealPhase.Data
