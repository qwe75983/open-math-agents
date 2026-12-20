import GlobalCurves
namespace ThreeCurves
open Denominator
set_option maxHeartbeats 3000000

/-- One integral point on the first cubic, with two extra requirements to
recover the signed pair differences. -/
def Target (u v k : ℤ) : Prop :=
  u%2=1 ∧ v%2=0 ∧ v≠0 ∧ 5*k=4*(v^5-u^5-4) ∧
  ∃ P Q x y : ℤ,
    Q^2=P*F (2*u^3*v) (u*v^2*(u^5+k)) P 1 ∧
    P=u*v*x^2 ∧ Q=u*v^2*x*(y^2+v^2) ∧
    x%2=1 ∧ y%2=0 ∧ y≠0 ∧ u^2≠x^2 ∧ v^2≠y^2

theorem target_iff (u v k : ℤ) : Target u v k ↔ ∃ x y, Core u v k x y := by
  constructor
  · rintro ⟨hu,hv,hv0,hk,P,Q,x,y,hP,hx',hy',hx,hy,hy0,hne,hne'⟩
    subst P Q
    unfold F at hP
    refine ⟨x,y,hu,hv,hx,hy,hv0,hy0,hne,hne',hk,?_⟩
    apply mul_left_cancel₀ (show u^2*v^3*x^2 ≠ 0 from mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (by omega)) (pow_ne_zero _ hv0)) (pow_ne_zero _ (by omega)))
    linear_combination hP
  · rintro ⟨x,y,hu,hv,hx,hy,hv0,hy0,hne,hne',hk,he⟩
    refine ⟨hu,hv,hv0,hk,_,_,x,y,?_,rfl,rfl,hx,hy,hy0,hne,hne'⟩
    unfold F
    linear_combination u^2*v^3*x^2*he

theorem unrestricted : Original ↔ Triple ∨ ∃ u v k, Target u v k ∧ Test u v k := by
  rw [global_iff]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨u,v,k,x,y,hc,ht⟩
    exact ⟨u,v,k,(target_iff _ _ _).2 ⟨x,y,hc⟩,ht⟩
  · rintro ⟨u,v,k,h,ht⟩
    obtain ⟨x,y,hc⟩ := (target_iff _ _ _).1 h
    exact ⟨u,v,k,x,y,hc,ht⟩

/-- For every odd u and v=u-1 ≠ 0 a zero-containing solution already
generates unbounded powers of two in point denominators on all three cubics. -/
theorem blind_spot (u v k : ℤ) (hu : u%2=1) (hv : v=u-1) (hn : v≠0)
    (hk : 5*k=4*(v^5-u^5-4)) : Test u v k ∧
    ∃ x y : ℤ, x%2=1 ∧ y%2=0 ∧ y≠0 ∧ y^2=v^2 ∧
    v*(y^2+v^2)^2-u*(x^2+u^2)^2=k := by
  have h0 : v%2=0 := by omega
  have ho := odd5 u
  have ho' := odd5 v
  have hk' : k%8=4 := by omega
  have h : v*((-v)^2+v^2)^2-u*((2-u)^2+u^2)^2=k := by
    rw [hv] at hk ⊢
    linarith only [hk]
  exact ⟨simultaneous u v (2-u) (-v) k hu h0 (by omega) (by omega) hn (by omega) hk' h,
    2-u,-v,by omega,by omega,by omega,by ring,h⟩

#print axioms target_iff
#print axioms unrestricted
#print axioms blind_spot
end ThreeCurves
