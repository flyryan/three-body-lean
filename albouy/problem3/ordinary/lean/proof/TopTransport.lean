import TopDetect

/-! A variation detecting a conserved element on one level induces a
variation detecting a leading term on the quadratic cone. Only
homogeneous elements on which both derivatives vanish are needed
to impose the required symmetries. -/
namespace Three
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] [CharZero K] (M : System R K)
    {F T B : Poly K} {D Z : hypersurface F → hypersurface F}

theorem Compatible.transport (f : Compatible B D Z) (l : LeadingBranch F T B)
    (h : Hom 2 T) (b : CutBound (cut F) Z)
    (dc : ∀ a∈M.P.base, D (cut F (C a))=0)
    (zc : ∀ a∈M.P.base, Z (cut F (C a))=0)
    {p} (u : D (cut F p)=0) (z : Z (cut F p)≠0) :
    ∃ Y, M.Der Y ∧ cut T (Y T)=0 ∧
    (∀ n a, Hom n a → D (cut F a)=0 → Z (cut F a)=0 → cut T (Y a)=0) ∧
      ∃ n q, q.totalDegree≤n ∧ D (cut F q)=0 ∧ cut T (Y (HC n q))≠0 := by
  have _i : (Ideal.span {T}).IsPrime := (Ideal.span_singleton_prime l.face.prime.ne_zero).mpr
    l.face.prime
  let A := hypersurface T
  let E := FractionRing A
  let j := algebraMap A E
  let ψ := j.comp (cut T)
  have inj : Function.Injective j := IsFractionRing.injective A E
  let : CharZero E := cut_char (cut T) j
  have ker (x) : ψ x=0 ↔ T∣x := (map_eq_zero_iff j inj).trans cut_zero
  obtain ⟨W,s,w,fix,le,n,r,q,k,v⟩ := f.visible l h b u z
  obtain ⟨U,t,e⟩ := TopSpan.leading w l h le ker
  have fixed (m a) (ha : Hom m a) (d : D (cut F a)=0) (g : Z (cut F a)=0) :
      U (ψ a)=0 := by
    have y := e m a 0 ⟨d,by rw [map_zero,fix _ g],ha.totalDegree_le,by simp⟩
    rwa [hc_hom ha,ite_eq_left rfl,show HC (m+s) (0 : Poly K)=0 from map_zero _,map_zero] at y
  obtain ⟨Y,y,_,a,na,eq⟩ := M.clear_over (cut T) (cut_onto _) t
    (fun x hx => fixed 0 (C x) (isHomogeneous_C _ _) (dc x hx) (zc x hx))
  have val (r) : ψ (Y r)=j a*U (ψ r) := eq r
  have zero (x) (q : U (ψ x)=0) : cut T (Y x)=0 := by
    apply inj
    change ψ (Y x)=j 0
    rw [val,q,map_zero,mul_zero]
  refine ⟨Y,y,zero T ?_,fun m r d g t => zero r (fixed m r d g t),n,r,k.2.2.1,k.1,?_⟩
  · rw [(ker _).mpr (dvd_refl _),t.zero]
  intro bad
  have x := val (HC n r)
  have r0 : ψ (Y (HC n r))=0 := by rw [show ψ=j.comp (cut T) from rfl,RingHom.comp_apply,bad,map_zero]
  rw [r0,e n r q k] at x
  exact mul_ne_zero ((map_ne_zero_iff _ inj).mpr na) ((ker _).not.mpr v) x.symm

#print axioms Compatible.transport
end
end Three
