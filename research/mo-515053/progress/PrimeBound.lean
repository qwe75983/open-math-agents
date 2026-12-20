import Principal

namespace Runge
open PellReduction CertificateBridge
set_option maxHeartbeats 2000000

theorem prime_seed (u x y : ℤ) (hu : 4 ≤ u) (hp : Prime (K u)) (hs : Seed u x y) :
    ∃ i : Bool, (x,y) = base i u := by
  obtain ⟨ha,hb,_,hn,_,_⟩ := crt_seed u x y (by omega) hs
  let A := (u+1)*y-u*x
  let r := x-y
  have hd : 0 < D u := by unfold D; positivity
  have he : A^2 - D u * |r|^2 = K u := by
    rw [sq_abs]
    unfold A r
    linarith only [hn]
  have hl : (u+1)*|r|^2 ≤ K u := by
    apply le_of_mul_le_mul_left _ (show 0<u by omega)
    change A^2 ≤ (u+1)*K u at hb
    unfold D at he
    linarith only [he,hb]
  obtain ⟨ha',hr⟩ := prime_base u A |r| (by omega) hp
    (le_trans hd.le ha.le) (abs_nonneg _) he hl
  unfold A D at ha'
  unfold r at hr
  rcases le_total x y with h|h
  · refine ⟨false,?_⟩
    have hxy : x-y= -1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr h)] at hr
      linarith only [hr]
    simp only [base,Bool.false_eq_true,↓reduceIte,Prod.mk.injEq]
    constructor <;> linarith only [ha',hxy,congrArg (fun z : ℤ => u*z) hxy]
  · refine ⟨true,?_⟩
    have hxy : x-y=1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr h)] at hr
      exact hr
    simp only [base,↓reduceIte,Prod.mk.injEq]
    constructor <;> linarith only [ha',hxy,congrArg (fun z : ℤ => u*z) hxy]

theorem growth (i : Bool) (n : ℕ) (u : ℤ) (hu : 4 ≤ u) :
    (4*u+1)^n*u^2 ≤ (orb i n u).1 ∧ (4*u+1)^n*u^2 ≤ (orb i n u).2 := by
  unfold orb
  induction n with
  | zero =>
    cases i <;> simp [base]
    constructor <;> nlinarith [hu]
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    simp only [step]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 2*u+1 by omega),
        mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ 2*(u+1) by omega),
        show 0 ≤ (4*u+1)^n*u^2 by positivity]
    · linarith only [mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ 2*u by omega),
        mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ 2*u+1 by omega)]

theorem depth (i : Bool) (n : ℕ) (u a b c d : ℤ) (hu : 4 ≤ u)
    (hab : a+b= -u) (hcd : c+d=u+1) (hne : a*b*c*d ≠ 0)
    (h : orb i n u = (a^2+b^2,c^2+d^2)) : 15 ≤ n := by
  by_contra! ht
  by_cases hz : n=0
  · subst n
    cases i <;> simp [orb,base] at h
    · have h0 : a*b=0 := by linarith only [h.1,congrArg (fun z : ℤ => z^2) hab]
      simp [h0] at hne
    · have h0 : c*d=0 := by linarith only [h.2,congrArg (fun z : ℤ => z^2) hcd]
      rw [mul_assoc _ c,h0,mul_zero] at hne
      exact hne rfl
  apply exclude i n (by omega) (by omega) u hu ((a-b)*(c-d))
  unfold prod
  rw [h]
  dsimp only
  have l : 2*(a^2+b^2)-u^2=(a-b)^2 := by
    linarith only [congrArg (fun z : ℤ => z^2) hab]
  have r : 2*(c^2+d^2)-(u+1)^2=(c-d)^2 := by
    linarith only [congrArg (fun z : ℤ => z^2) hcd]
  rw [l,r,mul_pow]

theorem prime_bound (u a b c d : ℤ) (hu : 4 ≤ u) (hp : Prime (K u))
    (hs : a+b+c+d=1) (hf : a^5+b^5+c^5+d^5=1) (hab : a+b= -u)
    (hne : a*b*c*d ≠ 0) :
    (4*u+1)^15*u^2 ≤ min (a^2+b^2) (c^2+d^2) := by
  have hx : 0<a^2+b^2 := by nlinarith [sq_nonneg (a-b)]
  have hy : 0<c^2+d^2 := by nlinarith [sq_nonneg (c-d)]
  obtain ⟨x,y,hseed,n,h⟩ := covers u _ _ (by omega) hx hy (transform u a b c d hs hf hab).1
  obtain ⟨i,hi⟩ := prime_seed u x y hu hp hseed
  rw [hi] at h
  change orb i n u = _ at h
  have hn := depth i n u a b c d hu hab (by omega) hne h
  have g := growth i n u hu
  rw [h] at g
  exact le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (show 1 ≤ 4*u+1 by omega) hn) (sq_nonneg u)) (le_min g.1 g.2)

#print axioms prime_seed
#print axioms depth
#print axioms prime_bound
end Runge
