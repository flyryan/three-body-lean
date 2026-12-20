import Rotor.Criterion

noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

variable [Fintype ι] [DecidableEq ι] {G T : ℝ}

/-- No symmetry data are supplied. Even specifying angular momentum
at one time gives exactly the same restrictions as prescribing it forever. -/
theorem angular_iff (e : Fin 4 ≃ ι) (hG : 0<G) (hm : ∀ i,0<m i)
    (r : Four.Row ι ℝ) (k : r (e 1)=r (e 0))
    (u : (r (e 2)-r (e 0)) ⨯₃ (r (e 3)-r (e 0)) ≠ 0) (X : V ℝ) :
    (∃ T q v, Future (fun i=>G*m i) T q v r ∧ ∃ t>T, angular m (q t) (v t) = X) ↔
    m (e 2)=m (e 3) ∧ len (r (e 2)-r (e 0))=len (r (e 3)-r (e 0)) ∧
      X≠0 ∧ (((r (e 2)-r (e 0))+(r (e 3)-r (e 0))) ⨯₃ X=0 ∨
        (m (e 0)=m (e 1) ∧ (r (e 2)-r (e 3)) ⨯₃ X=0)) := by
  have i : axisVector e true r = r (e 2)-r (e 3) := by
    simp only [axisVector,ite_true];abel
  constructor
  · rintro ⟨T,q,v,H,t,w,h⟩
    obtain ⟨s,l⟩:=required e hG hm r k u H
    obtain ⟨b,P,_⟩:=H.identify e hG hm r k u
    obtain ⟨a,y,d,f,n,g⟩:=frame_exists e b k u l
    obtain ⟨J,j,_⟩:=track g hm H.physical H.changes (eventually_gt_atTop _) H.linear P
    have F : ∀ z>T,angular m (q z) (v z) = X :=
      fun z r=>by rw [j.spin z r,←h,j.spin t w]
    obtain ⟨_,_,A,B,C⟩:=(criterion e b hG hm r k u X).mp ⟨T,q,v,H,P,F⟩
    refine ⟨s,l,B,?_⟩
    cases b
    · exact Or.inl C
    · exact Or.inr ⟨A rfl, by rw [i] at C;exact C⟩
  · rintro ⟨s,l,z,V⟩
    have o : ∃ b : Bool,(b=true → m (e 0)=m (e 1)) ∧ axisVector e b r ⨯₃ X=0 := by
      rcases V with y|⟨p,q⟩
      · exact ⟨false,(fun h=>by cases h),y⟩
      · exact ⟨true,fun _=>p,by rw [i]; exact q⟩
    obtain ⟨b,j,v⟩:=o
    obtain ⟨T,q,v,H,_,p⟩:=(criterion e b hG hm r k u X).mpr ⟨s,l,j,z,v⟩
    obtain ⟨t,w⟩:=exists_gt T
    exact ⟨T,q,v,H,t,w,p _ w⟩

/-- For each of the allowed modes and at the very same gravity and masses,
the possible signed limiting rates are exactly all the nonzero real numbers. -/
theorem rate_iff (g : Frame e b r a w d f n)
    (hG : 0<G) (hm : ∀ i,0<m i) (s : m (e 2)=m (e 3))
    (c : b=true → m (e 0)=m (e 1)) (v₀ : ℝ) :
    (∃ T q v, Future (fun i=>G*m i) T q v r ∧ Mode m e b (Ioi T) q v ∧
      Tendsto (fun t=>t^2 * rate e d (q t) (v t)) atTop (𝓝 v₀)) ↔ v₀≠0 := by
  constructor
  · rintro ⟨T,q,v,H,P,k⟩
    obtain ⟨J,j,_⟩:=track g hm H.physical H.changes (eventually_gt_atTop _) H.linear P
    rw [tendsto_nhds_unique k j.speed_limit]
    exact div_ne_zero j.nonzero (pow_ne_zero _ g.speed.ne')
  · intro z
    have k:=pow_ne_zero 2 g.speed.ne'
    obtain ⟨T,q,v,H,J⟩:=prescribe g hG hm s c (mul_ne_zero z k)
    exact ⟨T,q,v,H,J.symmetry,by simpa only [mul_div_cancel_right₀ _ k] using J.speed_limit⟩

end Rotor
