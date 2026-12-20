import Mathlib

/-!
A complete exclusion for pair sums -1 and 2 on the slice where both
the sum and the sum of fifth powers equal 1. The unrestricted four-term
problem is not settled by this result.
-/
open scoped NumberTheorySymbols
namespace BalancedPell
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def State (p t : ℤ) : Prop :=
  (p%69564=17 ∧ t%69564=6) ∨
  (p%69564=577 ∧ t%69564=204) ∨
  (p%69564=39781 ∧ t%69564=26724) ∨
  (p%69564=33049 ∧ t%69564=60792) ∨
  (p%69564=24073 ∧ t%69564=4284) ∨
  (p%69564=12853 ∧ t%69564=204)

theorem step_state {p t : ℤ} (hs : State p t) : State (2*p^2-1) (2*p*t) := by
  have h : (2*p^2-1)%69564 = (2*(p%69564)^2-1)%69564 := by
    have hc : p ≡ p%69564 [ZMOD 69564] := by simp [Int.ModEq]
    exact ((Int.ModEq.refl (2:ℤ)).mul (hc.pow 2)).sub (Int.ModEq.refl _)
  have h' : (2*p*t)%69564 = (2*(p%69564)*(t%69564))%69564 := by
    have hc : p ≡ p%69564 [ZMOD 69564] := by simp [Int.ModEq]
    have hd : t ≡ t%69564 [ZMOD 69564] := by simp [Int.ModEq]
    exact ((Int.ModEq.refl (2:ℤ)).mul hc).mul hd
  unfold State at *
  rw [h,h']
  rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
    rw [h1,h2] <;> decide +kernel

theorem tab1023 {p t L : ℤ} (hs : State p t) (hl : 0 < L)
    (he : L = 16*t+p ∨ L = 16*t-p) : J(1023 | L.toNat) = -1 := by
  have ho : Odd L.toNat := by rw [Nat.odd_iff]; unfold State at hs; omega
  rw [jacobiSym.mod_right _ ho]
  change J(1023 | L.toNat % 4092) = -1
  have hu : L.toNat % 4092 = 113 ∨
      L.toNat % 4092 = 79 ∨
      L.toNat % 4092 = 3841 ∨
      L.toNat % 4092 = 2687 ∨
      L.toNat % 4092 = 877 ∨
      L.toNat % 4092 = 3155 ∨
      L.toNat % 4092 = 3181 ∨
      L.toNat % 4092 = 2555 ∨
      L.toNat % 4092 = 2593 ∨
      L.toNat % 4092 = 3551 := by
    unfold State at hs
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases he with rfl|rfl <;> omega
  rcases hu with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem tab561 {p t L : ℤ} (hs : State p t) (hl : 0 < L)
    (he : L = 5*t+p ∨ L = 5*t-p) : J(561 | L.toNat) = -1 := by
  have ho : Odd L.toNat := by rw [Nat.odd_iff]; unfold State at hs; omega
  rw [jacobiSym.mod_right _ ho]
  change J(561 | L.toNat % 2244) = -1
  have hu : L.toNat % 2244 = 47 ∨
      L.toNat % 2244 = 13 ∨
      L.toNat % 2244 = 1597 ∨
      L.toNat % 2244 = 443 ∨
      L.toNat % 2244 = 613 ∨
      L.toNat % 2244 = 1835 ∨
      L.toNat % 2244 = 409 ∨
      L.toNat % 2244 = 1631 := by
    unfold State at hs
    rcases hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> rcases he with rfl|rfl <;> omega
  rcases hu with h|h|h|h|h|h|h|h <;> rw [h] <;> norm_num

theorem neg_one {a : ℕ} (h : a%4=1) : J(-1 | a) = 1 := by
  rw [jacobiSym.mod_right _ (show Odd a by rw [Nat.odd_iff]; omega)]
  change J(-1 | a%4) = 1
  rw [h,jacobiSym.one_right]

theorem no_residue (a p L m x : ℤ) (ha : 0<a) (hp : 0<p) (hl : 0<L)
    (ha4 : a%4=1) (hp4 : p%4=1) (hl2 : L%2=1)
    (hpa : a = 2*p^2-1) (hlm : L ∣ m*a-33)
    (hj : J(m*33 | L.toNat) = -1)
    (hr : L ≡ p*x^2 [ZMOD a] ∨ L ≡ -(p*x^2) [ZMOD a]) : False := by
  have ha' : (a.toNat:ℤ) = a := by omega
  have hp' : (p.toNat:ℤ) = p := by omega
  have hl' : (L.toNat:ℤ) = L := by omega
  have ha4' : a.toNat%4=1 := by omega
  have hp4' : p.toNat%4=1 := by omega
  have hw : J(p | a.toNat) = 1 := by
    have H := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd p.toNat by rw [Nat.odd_iff]; omega) ha4'
    rw [hp',ha'] at H
    rw [H, ← neg_one hp4']
    apply jacobiSym.mod_left'
    rw [hp']
    exact Int.modEq_iff_dvd.mpr ⟨-2*p, by rw [hpa]; ring⟩
  have hlw := jacobiSym.quadratic_reciprocity_one_mod_four' (show Odd L.toNat by rw [Nat.odd_iff]; omega) ha4'
  rw [hl',ha'] at hlw
  have hpos : 0 ≤ J(a | L.toNat) := by
    rw [← hlw]
    rcases hr with h | h
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = p*x^2 % (a.toNat:ℤ) by rw [ha']; exact h),
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
    · rw [jacobiSym.mod_left' (show L % (a.toNat:ℤ) = -(p*x^2) % (a.toNat:ℤ) by rw [ha']; exact h),
        ← neg_one_mul, jacobiSym.mul_left,neg_one ha4',one_mul,
        jacobiSym.mul_left,hw,jacobiSym.pow_left,one_mul]
      exact sq_nonneg _
  have hh : J(33 | L.toNat) = J(m*a | L.toNat) := by
    apply jacobiSym.mod_left'
    rw [hl']
    exact Int.modEq_iff_dvd.mpr hlm
  rw [jacobiSym.mul_left,hh,jacobiSym.mul_left] at hj
  nlinarith only [hj, mul_nonneg (sq_nonneg (J(m | L.toNat))) hpos]

theorem jacobi_block (p t a e x : ℤ) (hp : 0<p) (ht : 0<t)
    (hu : p^2 - 8*t^2=1) (hs : State p t) (ha : a=2*p^2-1)
    (he : e=1 ∨ e= -1)
    (hx : x^2+1 ≡ e*32*p*t [ZMOD a] ∨ 2*(x^2+1) ≡ e*20*p*t [ZMOD a]) : False := by
  have he2 : e^2=1 := by rcases he with rfl|rfl <;> decide
  have hp4 : p%4=1 := by unfold State at hs; omega
  have ht2 : t%2=0 := by unfold State at hs; omega
  have ha' : a=16*t^2+1 := by linarith
  have ha4 : a%4=1 := by omega
  have hap : 0<a := by nlinarith
  have hp5 : p < 5*t := by nlinarith
  rcases hx with hx|hx
  · let L := 16*t-e*p
    have hl : L=16*t+p ∨ L=16*t-p := by
      unfold L; rcases he with rfl|rfl <;> simp
    have hpos : 0<L := by omega
    apply no_residue a p L 31 x hap hp hpos ha4 hp4 (by omega) ha
    · refine ⟨2*(16*t+e*p),?_⟩
      unfold L
      linear_combination 31*ha + 64*hu + 2*p^2*he2
    · exact tab1023 hs hpos hl
    have h : L ≡ e*(p*x^2) [ZMOD a] := by
      obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hx
      apply Int.modEq_iff_dvd.mpr
      refine ⟨16*t-e*p*k, ?_⟩
      unfold L
      linear_combination -e*p*hk - 16*t*ha + 32*p^2*t*he2
    rcases he with rfl|rfl
    · left; simpa using h
    · right; simpa using h
  · let L := 5*t-e*p
    have hl : L=5*t+p ∨ L=5*t-p := by
      unfold L; rcases he with rfl|rfl <;> simp
    have hpos : 0<L := by omega
    apply no_residue a p L 17 x hap hp hpos ha4 hp4 (by omega) ha
    · refine ⟨16*(5*t+e*p),?_⟩
      unfold L
      linear_combination 17*ha + 50*hu + 16*p^2*he2
    · exact tab561 hs hpos hl
    have h : L ≡ e*(p*x^2) [ZMOD a] := by
      obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp hx
      have hh : 2*(e*(p*x^2)-L) = a*(10*t-e*p*k) := by
        unfold L
        linear_combination -e*p*hk - 10*t*ha + 20*p^2*t*he2
      apply Int.modEq_iff_dvd.mpr
      refine ⟨p^2*(10*t-e*p*k)-(e*(p*x^2)-L),?_⟩
      linear_combination p^2*hh + (e*(p*x^2)-L)*ha
    rcases he with rfl|rfl
    · left; simpa using h
    · right; simpa using h
#print axioms jacobi_block

def run (a b x y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (x,y)
  | n+1 =>
    let z := run a b x y n
    (a*z.1+2*b*z.2, b*z.1+a*z.2)

def Seed (x y : ℤ) : Prop := (x=1 ∧ y=2) ∨ (x=5 ∧ y=4)

theorem reduce_pell (X Y : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 2*Y^2-X^2=7) :
    ∃ x y : ℤ, ∃ n : ℕ, Seed x y ∧ run 3 2 x y n = (X,Y) := by
  by_cases h : Y ≤ 5
  · have hb : X ≤ 6 := by nlinarith
    have hs : Seed X Y := by
      unfold Seed
      revert hn
      interval_cases Y <;> interval_cases X <;> decide
    exact ⟨X,Y,0,hs,rfl⟩
  have hu : 0 < 3*X-4*Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 4*Y-3*X by omega) (show 0 ≤ 4*Y+3*X by omega)]
  have hv : 0 < 3*Y-2*X := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ 2*X-3*Y by omega) (show 0 ≤ 2*X+3*Y by omega)]
  have hv' : 3*Y-2*X < Y := by
    by_contra! h0
    nlinarith [mul_nonneg (show 0 ≤ Y-X by omega) (show 0 ≤ Y+X by omega)]
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell (3*X-4*Y) (3*Y-2*X) hu hv (by linear_combination hn)
  refine ⟨x,y,n+1,hs,?_⟩
  rw [run,hr]
  dsimp
  congr 1 <;> ring
termination_by Y.toNat
decreasing_by omega

theorem twice (a b x y : ℤ) (n : ℕ) (hn : a^2-2*b^2=1) :
    run a b x y (2*n) = run (2*a^2-1) (2*a*b) x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega, run,run,ih,run]
    dsimp
    congr 1
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).1 * hn
    · linear_combination -(run (2*a^2-1) (2*a*b) x y n).2 * hn

theorem odd_step (a b x y : ℤ) (n : ℕ) (hn : a^2-2*b^2=1) :
    ∃ e : ℤ, (e=1 ∨ e= -1) ∧
      (run a b x y (2*n+1)).1 ≡ e*2*b*y [ZMOD a] ∧
      (run a b x y (2*n+1)).2 ≡ e*b*x [ZMOD a] := by
  induction n with
  | zero =>
    refine ⟨1,Or.inl rfl,?_,?_⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-x, by ring⟩
    · simp only [run]
      exact Int.modEq_iff_dvd.mpr ⟨-y, by ring⟩
  | succ n ih =>
    obtain ⟨e,he,hx,hy⟩ := ih
    let z := run a b x y (2*n+1)
    rw [show 2*(n+1)+1=2*n+1+1+1 by omega, run, run]
    refine ⟨-e,by omega,?_,?_⟩
    · apply Int.ModEq.trans (b := -z.1)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.1-4*b*z.2,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).1 * hn
      · simpa [z] using hx.neg
    · apply Int.ModEq.trans (b := -z.2)
      · apply Int.modEq_iff_dvd.mpr
        refine ⟨-2*a*z.2-2*b*z.1,?_⟩
        dsimp [z]
        linear_combination (run a b x y (2*n+1)).2 * hn
      · simpa [z] using hy.neg
#print axioms reduce_pell
#print axioms twice
#print axioms odd_step

theorem higher (x y X Y w z : ℤ) (hs : Seed x y) (hw : w^2+1=2*X) (hz : 2*(z^2+1)=Y)
    (p t : ℤ) (hp : 0<p) (ht : 0<t) (hu : p^2-8*t^2=1) (hst : State p t)
    (n : ℕ) (hn : 0<n) (hr : run (2*p^2-1) (4*p*t) x y n = (X,Y)) : False := by
  let a := 2*p^2-1
  let b := 4*p*t
  have hnorm : a^2-2*b^2=1 := by
    unfold a b
    linear_combination 4*p^2*hu
  rcases Nat.even_or_odd n with ⟨k,hk⟩|⟨k,hk⟩
  · rw [show n=2*k by omega,twice _ _ _ _ _ hnorm] at hr
    have hap : 0<a := by unfold a; nlinarith
    apply higher x y X Y w z hs hw hz a (2*p*t) hap (by positivity) (by
      unfold a
      linear_combination 4*p^2*hu) (step_state hst) k (by omega)
    change run (2*a^2-1) (2*a*b) x y k = (X,Y) at hr
    rw [show 4*a*(2*p*t) = 2*a*b by unfold b; ring]
    exact hr
  · rw [hk] at hr
    obtain ⟨e,he,h1,h2⟩ := odd_step a b x y k hnorm
    change run a b x y (2*k+1) = (X,Y) at hr
    rw [hr] at h1 h2
    dsimp only at h1 h2
    rcases hs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · apply jacobi_block p t a e w hp ht hu hst rfl he
      left
      rw [hw,show e*32*p*t=2*(e*2*b*2) by unfold b; ring]
      exact (Int.ModEq.refl _).mul h1
    · apply jacobi_block p t a e z hp ht hu hst rfl he
      right
      rw [hz,show e*20*p*t=e*b*5 by unfold b; ring]
      exact h2
termination_by n
decreasing_by omega

theorem four_res (x y : ℤ) (n : ℕ) :
    (run 3 2 x y (4*n)).1 % 8 = x%8 ∧ (run 3 2 x y (4*n)).2 % 8 = y%8 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show 4*(n+1)=4*n+1+1+1+1 by omega,run,run,run,run]
    dsimp
    omega

theorem pell_solution (X Y w z : ℤ) (hx : 0<X) (hy : 0<Y) (hn : 2*Y^2-X^2=7)
    (hw : w^2+1=2*X) (hz : 2*(z^2+1)=Y) : Seed X Y := by
  obtain ⟨x,y,n,hs,hr⟩ := reduce_pell X Y hx hy hn
  by_cases hn0 : n=0
  · subst n
    simp [run] at hr
    obtain ⟨rfl,rfl⟩ := hr
    exact hs
  have hsq (a : ℤ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
    have hh : a ≡ a%8 [ZMOD 8] := by simp [Int.ModEq]
    rw [show a^2%8=(a%8)^2%8 from hh.pow 2]
    have h0 : 0 ≤ a%8 := by omega
    have h1 : a%8 ≤ 7 := by omega
    generalize a%8 = u at h0 h1 ⊢
    interval_cases u <;> decide
  have hw' := hsq w
  have hz' := hsq z
  let k := n/4
  have hh := four_res x y k
  rcases (show n=4*k ∨ n=4*k+1 ∨ n=4*k+1+1 ∨ n=4*k+1+1+1 by unfold k; omega)
    with h|h|h|h
  · rw [h,show 4*k=2*(2*k) by omega, twice 3 2 x y _ (by decide)] at hr
    change run 17 12 x y (2*k) = (X,Y) at hr
    rw [twice 17 12 x y _ (by decide)] at hr
    exact (higher x y X Y w z hs hw hz 17 6 (by decide) (by decide) (by decide)
      (by unfold State; decide) k (by omega) hr).elim
  all_goals
    rw [h] at hr
    simp only [run,Prod.mk.injEq] at hr
    unfold Seed at hs
    exfalso
    omega
#print axioms pell_solution

/-- The balanced equation in the original four signed coordinates. -/
theorem pair_minus_one (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b= -1) : a*b*c*d=0 := by
  have ha : a= -b-1 := by omega
  have hd : d=2-c := by omega
  subst a d
  let X := (b+1)^2+b^2
  let Y := c^2+(2-c)^2
  have hn : 2*Y^2-X^2=7 := by
    unfold X Y
    apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
    linear_combination 4*hf
  have hw : (2*b+1)^2+1=2*X := by unfold X; ring
  have hz : 2*((c-1)^2+1)=Y := by unfold Y; ring
  have hx : 0<X := by nlinarith [sq_nonneg (2*b+1)]
  have hy : 0<Y := by nlinarith [sq_nonneg (c-1)]
  rcases pell_solution X Y (2*b+1) (c-1) hx hy hn hw hz with ⟨h,_⟩|⟨_,h⟩
  · have hb : (-b-1)*b=0 := by unfold X at h; linarith
    rw [hb]; ring
  · have hc : c*(2-c)=0 := by unfold Y at h; linarith
    rw [mul_assoc _ c, hc, mul_zero]

theorem exclude_pair (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    a+b ≠ -1 ∧ a+b ≠ 2 := by
  refine ⟨fun h => hne (pair_minus_one a b c d hs hf h), fun h => hne ?_⟩
  have ht := pair_minus_one c d a b (by omega) (by linarith) (by omega)
  linear_combination ht

#print axioms pair_minus_one
#print axioms exclude_pair

private theorem pair_one (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hp : a+b=1) : a*b*c*d=0 := by
  have ha : a=1-b := by omega
  have hd : d= -c := by omega
  subst a d
  have h : (1-b)*b * (5*(b^2-b+1)) = 0 := by linear_combination -hf
  have ht : 0 < 5*(b^2-b+1) := by nlinarith [sq_nonneg (2*b-1)]
  rw [(mul_eq_zero.mp h).resolve_right (ne_of_gt ht)]
  ring

/-- By permutation the same dichotomy holds for all six pair sums. -/
theorem pair_range (a b c d : ℤ) (hs : a+b+c+d=1)
    (hf : a^5+b^5+c^5+d^5=1) (hne : a*b*c*d ≠ 0) :
    a+b ≤ -2 ∨ 3 ≤ a+b := by
  have h01 : a+b ≠ 1 := fun h => hne (pair_one a b c d hs hf h)
  have h00 : a+b ≠ 0 := by
    intro h
    have ht := pair_one c d a b (by omega) (by linarith) (by omega)
    apply hne
    linear_combination ht
  have := exclude_pair a b c d hs hf hne
  omega

#print axioms pair_range
end BalancedPell

