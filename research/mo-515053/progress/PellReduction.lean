import Mathlib

/-!
The balanced equation with arbitrary positive pair-gap u.
Reduce the auxiliary Pell equation by the unit (2u+1) + 2√(u(u+1)).
No claim is made that this preserves the square conditions.
-/
namespace PellReduction
set_option maxHeartbeats 2000000

def D (u : ℤ) : ℤ := u*(u+1)
def K (u : ℤ) : ℤ := (D u)^2+D u+1

theorem transform (u a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -u) :
    let X := a^2+b^2
    let Y := c^2+d^2
    (u+1)*Y^2-u*X^2=K u ∧
    ((u+1)*Y-u*X)^2-D u*(X-Y)^2=K u ∧
    2*X-u^2=(a-b)^2 ∧ 2*Y-(u+1)^2=(c-d)^2 := by
  have ha : a= -b-u := by omega
  have hd : d=u+1-c := by omega
  subst a d
  dsimp only
  unfold K D
  refine ⟨?_,?_,by ring,by ring⟩ <;>
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide) <;>
    linear_combination 4*hf

theorem norm_pos (u : ℤ) (hu : 1≤u) : 0 < K u := by
  unfold K D
  positivity

theorem descent_step (u A r : ℤ) (hu : 1≤u) (ha : 0≤A) (hr : 0≤r)
    (hn : A^2-D u*r^2=K u) (hb : K u < (u+1)*r^2) :
    let a := |(2*u+1)*A-2*D u*r|
    let b := |(2*u+1)*r-2*A|
    b < r ∧ a^2-D u*b^2=K u := by
  have hk := norm_pos u hu
  dsimp only
  constructor
  · unfold D at hn
    have h1 : u*r < A := by
      by_contra! h
      nlinarith only [hk,hn,sq_nonneg r, mul_nonneg (by omega : 0≤u) (sq_nonneg r),
        mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u*r+A by positivity)]
    have h2 : A < (u+1)*r := by
      by_contra! h
      nlinarith only [hb,hn,mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ A+(u+1)*r by positivity)]
    rw [abs_lt]
    constructor <;> linarith
  · rw [sq_abs,sq_abs]
    unfold D at hn ⊢
    linear_combination hn

inductive Chain (u : ℤ) : ℤ → ℤ → Prop where
  | base (A r : ℤ) (ha : 0≤A) (hr : 0≤r) (hn : A^2-D u*r^2=K u)
      (hb : (u+1)*r^2 ≤ K u) : Chain u A r
  | step (A r : ℤ) (ha : 0≤A) (hr : 0≤r) (hn : A^2-D u*r^2=K u)
      (hlt : |(2*u+1)*r-2*A| < r)
      (next : Chain u |(2*u+1)*A-2*D u*r| |(2*u+1)*r-2*A|) : Chain u A r

theorem reduce (u A r : ℤ) (hu : 1≤u) (ha : 0≤A) (hr : 0≤r)
    (hn : A^2-D u*r^2=K u) : Chain u A r := by
  by_cases hb : (u+1)*r^2 ≤ K u
  · exact .base _ _ ha hr hn hb
  obtain ⟨hlt,he⟩ := descent_step u A r hu ha hr hn (lt_of_not_ge hb)
  exact .step _ _ ha hr hn hlt (reduce u _ _ hu (abs_nonneg _) (abs_nonneg _) he)
termination_by r.toNat
decreasing_by
  have := abs_nonneg ((2*u+1)*r-2*A)
  omega

theorem original (u a b c d : ℤ) (hu : 1≤u) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -u) :
    Chain u |(u+1)*(c^2+d^2)-u*(a^2+b^2)| |(a^2+b^2)-(c^2+d^2)| := by
  apply reduce u _ _ hu (abs_nonneg _) (abs_nonneg _)
  rw [sq_abs,sq_abs]
  exact (transform u a b c d hs hf hp).2.1

private theorem bound (v c A r N : ℤ) (hv : 0<v) (hc : 0<c) (hn : 0<N)
    (hr : v*r^2 ≤ N) (he : A^2 ≤ v*N) (hb : (v+c)^2 < v*N) :
    (A+c*r)^2 < N^2 := by
  have hi : A^2+v*c*r^2 ≤ (v+c)*N := by
    nlinarith only [he,mul_le_mul_of_nonneg_left hr hc.le]
  apply lt_of_mul_lt_mul_left _ hv.le
  nlinarith only [mul_le_mul_of_nonneg_left hi (show 0≤v+c by positivity),
    mul_lt_mul_of_pos_right hb hn, mul_nonneg hc.le (sq_nonneg (A-v*r))]

theorem reduced_size (u A r : ℤ) (hu : 2≤u)
    (hn : A^2-D u*r^2=K u) (hb : (u+1)*r^2 ≤ K u) :
    (A+(D u+1)*r)^2 < K u ^ 2 := by
  have hk := norm_pos u (by omega)
  apply bound (u+1) (D u+1) A r (K u) (by omega) (by unfold D; positivity) hk hb
  · have h : D u * r^2 ≤ u*K u := by
      unfold D
      nlinarith only [mul_le_mul_of_nonneg_left hb (by omega : 0≤u)]
    linarith only [h,hn]
  · let x := u-2
    have hx : 0≤x := by unfold x; omega
    have he : (u+1)*K u-(u+1+(D u+1))^2 =
        x^5+12*x^4+56*x^3+123*x^2+118*x+29 := by unfold K D x; ring
    have : 0 < x^5+12*x^4+56*x^3+123*x^2+118*x+29 := by positivity
    linarith only [he,this]

theorem factor (u A r : ℤ) (hn : A^2-D u*r^2=K u) :
    (A-(D u+1)*r)*(A+(D u+1)*r)=K u*(1-r^2) := by
  unfold K at hn ⊢
  linear_combination hn

private theorem dvd_small (N x : ℤ) (hd : N ∣ x) (hs : x^2 < N^2) : x=0 := by
  by_contra hx
  have h := Int.natAbs_le_of_dvd_ne_zero hd hx
  have hu : |N| ≤ |x| := by
    simpa only [Int.natCast_natAbs] using (show (N.natAbs:ℤ) ≤ (x.natAbs:ℤ) by exact_mod_cast h)
  nlinarith [sq_abs N, sq_abs x, mul_nonneg (sub_nonneg.mpr hu)
    (add_nonneg (abs_nonneg x) (abs_nonneg N))]

theorem prime_base (u A r : ℤ) (hu : 2≤u) (hp : Prime (K u))
    (ha : 0≤A) (hr : 0≤r) (hn : A^2-D u*r^2=K u)
    (hb : (u+1)*r^2 ≤ K u) : A=D u+1 ∧ r=1 := by
  have hk := norm_pos u (by omega)
  have hs := reduced_size u A r hu hn hb
  have hf := factor u A r hn
  have hd : K u ∣ (A-(D u+1)*r)*(A+(D u+1)*r) := ⟨_,hf⟩
  have ha' : 0<A := by nlinarith [show 0≤D u*r^2 by unfold D; positivity]
  have hc : 0≤(D u+1)*r := by unfold D; positivity
  rcases hp.dvd_or_dvd hd with h|h
  · have hm := dvd_small _ _ h (by nlinarith only [hs,mul_nonneg ha hc])
    rw [hm,zero_mul] at hf
    have h0 := (mul_eq_zero.mp hf.symm).resolve_left hk.ne'
    have h1 : r=1 := by nlinarith
    rw [h1,mul_one] at hm
    exact ⟨sub_eq_zero.mp hm,h1⟩
  · have hm := dvd_small _ _ h hs
    linarith

def down (u : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (|(2*u+1)*z.1-2*D u*z.2|, |(2*u+1)*z.2-2*z.1|)

theorem prime_termination (u A r : ℤ) (hu : 2≤u) (hp : Prime (K u))
    (h : Chain u A r) : ∃ n : ℕ, (down u)^[n] (A,r) = (D u+1,1) := by
  induction h with
  | base a b ha hb hn ht =>
    obtain ⟨h1,h2⟩ := prime_base u a b hu hp ha hb hn ht
    exact ⟨0,by simp [h1,h2]⟩
  | step a b _ _ _ _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    rw [Function.iterate_succ_apply]
    exact hn

theorem all_prime_gaps (u a b c d : ℤ) (hu : 2≤u) (hp : Prime (K u))
    (hs : a+b+c+d=1) (hf : a^5+b^5+c^5+d^5=1) (hab : a+b= -u) :
    ∃ n : ℕ, (down u)^[n] (|(u+1)*(c^2+d^2)-u*(a^2+b^2)|,
      |(a^2+b^2)-(c^2+d^2)|) = (D u+1,1) :=
  prime_termination u _ _ hu hp (original u a b c d (by omega) hs hf hab)

#print axioms transform
#print axioms descent_step
#print axioms all_prime_gaps
#print axioms original
#print axioms prime_base
end PellReduction

