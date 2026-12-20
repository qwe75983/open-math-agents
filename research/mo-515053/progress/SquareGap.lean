import Mathlib
/-!
An exact factor criterion for opposing positive square gaps in a signed
sum of four fifth powers. The descent excludes a degeneracy in the
divisibility test. This does not settle unrestricted gaps.
-/
namespace SquareGap
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000


/-- Descent using the anisotropy of x²+y² modulo 3. -/
theorem descent (h z : ℤ) (hh : (h : ZMod 3) ≠ 0) (hz : (z : ZMod 3) = 0)
    (x y : ℤ) (hy : y ≠ 0) (he : h*(x^2+y^2)=z*y^2) : False := by
  have ht : ∀ a b : ZMod 3, a^2+b^2=0 → a=0 ∧ b=0 := by decide +kernel
  have hm := congrArg (fun t : ℤ => (t : ZMod 3)) he
  push_cast at hm
  rw [hz, zero_mul] at hm
  obtain ⟨hx,hy'⟩ := ht _ _ ((mul_eq_zero.mp hm).resolve_left hh)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hx hy'
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy'
  norm_num at ha hb
  subst x y
  have hb' : b ≠ 0 := by intro h0; simp [h0] at hy
  apply descent h z hh hz a b hb'
  linarith only [he]
termination_by y.natAbs
decreasing_by
  rw [hb, Int.natAbs_mul]
  have := Int.natAbs_pos.mpr hb'
  norm_num
  omega

/-- A gap always divides a NONZERO integer. This also works for a negative i. -/
theorem obstruction (r s e i w : ℤ) (hs : 0 < s) (he : e=1 ∨ e= -1)
    (hm : ((r : ZMod 3)^2 - (s : ZMod 3)^2) = (e : ZMod 3))
    (hf : 5*i*s*(w^2+s^4)=s^10-r^10-4*e+5*i^2) :
    s ∣ 5*i^2-r^10-4*e ∧ 5*i^2-r^10-4*e ≠ 0 := by
  constructor
  · refine ⟨5*i*(w^2+s^4)-s^9, ?_⟩
    linarith only [hf]
  intro h0
  rcases he with rfl | rfl
  · have ht : ∀ a b c : ZMod 3, a^2-b^2=1 → 5*c^2-a^10-4*1=0 →
        5*c ≠ 0 ∧ b^5 = 0 := by decide +kernel
    have hu := congrArg (fun t : ℤ => (t : ZMod 3)) h0
    push_cast at hu hm
    obtain ⟨hi,hb⟩ := ht _ _ _ hm hu
    apply descent (5*i) (s^5) (by push_cast; exact hi) (by push_cast; exact hb)
      w (s^2) (by positivity)
    apply mul_left_cancel₀ (ne_of_gt hs)
    linarith only [hf, h0]
  · have ht : ∀ a c : ZMod 11, 5*c^2-a^10-4*(-1) ≠ 0 := by decide +kernel
    have hu := congrArg (fun t : ℤ => (t : ZMod 11)) h0
    push_cast at hu
    exact ht _ _ hu

def weight (r b : ℤ) : ℤ := r*((b+r^2)^2+b^2)

theorem identity (r b : ℤ) :
    4*((b+r^2)^5-b^5) = 5*weight r b ^ 2 - r^10 := by
  unfold weight
  ring

theorem weight_pos (r b : ℤ) (hr : 0 < r) : 0 < weight r b := by
  unfold weight
  apply mul_pos hr
  by_cases hb : b = 0
  · subst b
    positivity
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

theorem gap_mod (r s b d e : ℤ)
    (h : (b+r^2)^5+d^5-b^5-(d+s^2)^5=e) :
    (r : ZMod 3)^2 - (s : ZMod 3)^2 = (e : ZMod 3) := by
  have ht : ∀ a : ZMod 3, a^5=a := by decide +kernel
  have hm := congrArg (fun t : ℤ => (t : ZMod 3)) h
  push_cast at hm
  simp only [ht] at hm
  linear_combination hm

/-- Simultaneous restrictions on the smaller factor. No height assumptions. -/
theorem necessary (r s b d e : ℤ) (hr : 0 < r) (hrs : r < s)
    (he : e=1 ∨ e= -1) (h : (b+r^2)^5+d^5-b^5-(d+s^2)^5=e) :
    ∃ i j : ℤ, 0 < i ∧ i < j ∧ 5*i*j = s^10-r^10-4*e ∧
      i = weight s d - weight r b ∧ j = weight s d + weight r b ∧
      (s ∣ 5*i^2-r^10-4*e ∧ 5*i^2-r^10-4*e ≠ 0) ∧
      (r ∣ 5*i^2-s^10+4*e ∧ 5*i^2-s^10+4*e ≠ 0) := by
  have hs := hr.trans hrs
  have hm := gap_mod r s b d e h
  let i := weight s d - weight r b
  let j := weight s d + weight r b
  have hf : 5*i*j = s^10-r^10-4*e := by
    unfold i j
    linear_combination -4*h + identity r b - identity s d
  have hj : 0 < j := add_pos (weight_pos s d hs) (weight_pos r b hr)
  have hi : 0 < i := by
    have hg : r^10+4 < s^10 := by
      have h1 : r^9 < s^9 := pow_lt_pow_left₀ hrs hr.le (by decide)
      have h2 : (2:ℤ)^9 ≤ s^9 := pow_le_pow_left₀ (by decide) (by omega) _
      nlinarith only [mul_lt_mul_of_pos_left h1 hr, mul_le_mul_of_nonneg_right
        (show r+1 ≤ s by omega) (show 0 ≤ s^9 by omega), h2]
    by_contra! hi'
    have := mul_nonpos_of_nonpos_of_nonneg (show 5*i ≤ 0 by omega) hj.le
    omega
  have ij : i < j := by unfold i j; linarith only [weight_pos r b hr]
  refine ⟨i,j,hi,ij,hf,rfl,rfl,?_,?_⟩
  · apply obstruction r s e i (2*d+s^2) hs he hm
    dsimp only [i,j,weight] at hf ⊢
    linear_combination hf
  · have ht := obstruction s r (-e) (-i) (2*b+r^2) hr (by omega)
      (by push_cast; linear_combination -hm) (by
        dsimp only [i,j,weight] at hf ⊢
        linear_combination -hf)
    rw [show 5*(-i)^2-s^10-4*(-e)=5*i^2-s^10+4*e by ring] at ht
    exact ht

/-- The factor test, including the two perfect-square checks, is exact.
The coordinates are allowed to vanish here, so exclusions cover nonzero inputs too. -/
theorem factor_iff (r s e : ℤ) (hr : 0 < r) (hrs : r < s) (he : e=1 ∨ e= -1) :
    (∃ b d : ℤ, (b+r^2)^5+d^5-b^5-(d+s^2)^5=e) ↔
    ∃ i j x y : ℤ, 0 < i ∧ i < j ∧ 5*i*j = s^10-r^10-4*e ∧
      j-i = r*(x^2+r^4) ∧ j+i = s*(y^2+s^4) ∧
      2 ∣ x-r^2 ∧ 2 ∣ y-s^2 := by
  constructor
  · rintro ⟨b,d,h⟩
    obtain ⟨i,j,hi,hij,hf,ei,ej,_,_⟩ := necessary r s b d e hr hrs he h
    refine ⟨i,j,2*b+r^2,2*d+s^2,hi,hij,hf,?_,?_,⟨b,?_⟩,⟨d,?_⟩⟩
    · rw [ei,ej]; unfold weight; ring
    · rw [ei,ej]; unfold weight; ring
    · ring
    · ring
  · rintro ⟨i,j,x,y,_,_,hf,hx,hy,⟨b,hb⟩,⟨d,hd⟩⟩
    rw [show x = 2*b+r^2 by omega] at hx
    rw [show y = 2*d+s^2 by omega] at hy
    have ex : j-i = 2 * weight r b := by unfold weight; linear_combination hx
    have ey : j+i = 2 * weight s d := by unfold weight; linear_combination hy
    rw [show i = weight s d - weight r b by omega,
        show j = weight s d + weight r b by omega] at hf
    refine ⟨b,d,?_⟩
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination identity r b - identity s d - hf

/-- When the second root is large relative to the first, small factors are impossible. -/
theorem factor_lower_bound (r s b d e : ℤ) (hr : 0 < r) (hrs : r < s)
    (he : e=1 ∨ e= -1) (h : (b+r^2)^5+d^5-b^5-(d+s^2)^5=e)
    (hbig : r^10 + 4*e < s) :
    s + r^10 + 4*e ≤ 5*(weight s d - weight r b)^2 := by
  obtain ⟨i,j,_,_,_,ei,_,⟨hd,hn⟩,_⟩ := necessary r s b d e hr hrs he h
  have ha := Int.natAbs_le_of_dvd_ne_zero hd hn
  rw [← ei]
  have := sq_nonneg i
  omega

theorem prime_test (r s b d e : ℤ) (hr : 0 < r) (hrs : r < s)
    (he : e=1 ∨ e= -1) (h : (b+r^2)^5+d^5-b^5-(d+s^2)^5=e)
    (k : ℕ) (hk : 5*(k:ℤ) = s^10-r^10-4*e) (hp : k.Prime) :
    s ∣ (k:ℤ)+1 ∧ r ∣ (k:ℤ)-1 ∧
    (s ∣ 5-r^10-4*e ∧ 5-r^10-4*e ≠ 0) ∧
    (r ∣ 5-s^10+4*e ∧ 5-s^10+4*e ≠ 0) := by
  obtain ⟨i,j,hi,hij,hf,ei,ej,hs,hr'⟩ := necessary r s b d e hr hrs he h
  have hmul : (k:ℤ) = i*j := by linarith only [hf,hk]
  have hn : k = i.natAbs*j.natAbs := by
    simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hmul
  have hi1 : i = 1 := by
    rcases hp.eq_one_or_self_of_dvd i.natAbs ⟨_,hn⟩ with hz | hz
    · omega
    · have ht : i < i*j := by nlinarith
      omega
  have hj : j = (k:ℤ) := by rw [hi1, one_mul] at hmul; exact hmul.symm
  refine ⟨?_,?_,?_⟩
  · refine ⟨2*((d+s^2)^2+d^2), ?_⟩
    unfold weight at ei ej
    linarith only [hi1,hj,ei,ej]
  · refine ⟨2*((b+r^2)^2+b^2), ?_⟩
    unfold weight at ei ej
    linarith only [hi1,hj,ei,ej]
  rw [hi1] at hs hr'
  norm_num at hs hr'
  exact ⟨hs, hr'⟩

private theorem prime1999988191 : Nat.Prime 1999988191 := by
  apply lucas_primality _ 11
  · change (11 : ZMod 1999988191) ^ 1999988190 = 1
    reduce_mod_char
  intro q hq hd
  rw [show 1999988191 - 1 = 2 * 3 * 3 * 5 * 29 * 67 * 11437 by decide] at hd
  simp only [hq.dvd_mul, Nat.dvd_prime (by norm_num : Nat.Prime 2),
    Nat.dvd_prime (by norm_num : Nat.Prime 3),
    Nat.dvd_prime (by norm_num : Nat.Prime 5),
    Nat.dvd_prime (by norm_num : Nat.Prime 29),
    Nat.dvd_prime (by norm_num : Nat.Prime 67),
    Nat.dvd_prime (by norm_num : Nat.Prime 11437), hq.ne_one, false_or] at hd
  rcases hd with ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl)
  · change (11 : ZMod 1999988191) ^ 999994095 ≠ 1
    reduce_mod_char
    decide
  · change (11 : ZMod 1999988191) ^ 666662730 ≠ 1
    reduce_mod_char
    decide
  · change (11 : ZMod 1999988191) ^ 666662730 ≠ 1
    reduce_mod_char
    decide
  · change (11 : ZMod 1999988191) ^ 399997638 ≠ 1
    reduce_mod_char
    decide
  · change (11 : ZMod 1999988191) ^ 68965110 ≠ 1
    reduce_mod_char
    decide
  · change (11 : ZMod 1999988191) ^ 29850570 ≠ 1
    reduce_mod_char
    decide
  · change (11 : ZMod 1999988191) ^ 174870 ≠ 1
    reduce_mod_char
    decide

private theorem prime12381519719 : Nat.Prime 12381519719 := by
  apply lucas_primality _ 7
  · change (7 : ZMod 12381519719) ^ 12381519718 = 1
    reduce_mod_char
  intro q hq hd
  rw [show 12381519719 - 1 = 2 * 54419 * 113761 by decide] at hd
  simp only [hq.dvd_mul, Nat.dvd_prime (by norm_num : Nat.Prime 2),
    Nat.dvd_prime (by norm_num : Nat.Prime 54419),
    Nat.dvd_prime (by norm_num : Nat.Prime 113761), hq.ne_one, false_or] at hd
  rcases hd with ((rfl | rfl) | rfl)
  · change (7 : ZMod 12381519719) ^ 6190759859 ≠ 1
    reduce_mod_char
    decide
  · change (7 : ZMod 12381519719) ^ 227522 ≠ 1
    reduce_mod_char
    decide
  · change (7 : ZMod 12381519719) ^ 108838 ≠ 1
    reduce_mod_char
    decide

private theorem prime80215669 : Nat.Prime 80215669 := by
  apply lucas_primality _ 10
  · change (10 : ZMod 80215669) ^ 80215668 = 1
    reduce_mod_char
  intro q hq hd
  rw [show 80215669 - 1 = 2 * 2 * 3 * 3 * 13 * 171401 by decide] at hd
  simp only [hq.dvd_mul, Nat.dvd_prime (by norm_num : Nat.Prime 2),
    Nat.dvd_prime (by norm_num : Nat.Prime 3),
    Nat.dvd_prime (by norm_num : Nat.Prime 13),
    Nat.dvd_prime (by norm_num : Nat.Prime 171401), hq.ne_one, false_or] at hd
  rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · change (10 : ZMod 80215669) ^ 40107834 ≠ 1
    reduce_mod_char
    decide
  · change (10 : ZMod 80215669) ^ 40107834 ≠ 1
    reduce_mod_char
    decide
  · change (10 : ZMod 80215669) ^ 26738556 ≠ 1
    reduce_mod_char
    decide
  · change (10 : ZMod 80215669) ^ 26738556 ≠ 1
    reduce_mod_char
    decide
  · change (10 : ZMod 80215669) ^ 6170436 ≠ 1
    reduce_mod_char
    decide
  · change (10 : ZMod 80215669) ^ 468 ≠ 1
    reduce_mod_char
    decide

private theorem prime5775528169 : Nat.Prime 5775528169 := by
  apply lucas_primality _ 14
  · change (14 : ZMod 5775528169) ^ 5775528168 = 1
    reduce_mod_char
  intro q hq hd
  rw [show 5775528169 - 1 = 2 * 2 * 2 * 3 * 3 * 80215669 by decide] at hd
  simp only [hq.dvd_mul, Nat.dvd_prime (by norm_num : Nat.Prime 2),
    Nat.dvd_prime (by norm_num : Nat.Prime 3),
    Nat.dvd_prime prime80215669, hq.ne_one, false_or] at hd
  rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · change (14 : ZMod 5775528169) ^ 2887764084 ≠ 1
    reduce_mod_char
    decide
  · change (14 : ZMod 5775528169) ^ 2887764084 ≠ 1
    reduce_mod_char
    decide
  · change (14 : ZMod 5775528169) ^ 2887764084 ≠ 1
    reduce_mod_char
    decide
  · change (14 : ZMod 5775528169) ^ 1925176056 ≠ 1
    reduce_mod_char
    decide
  · change (14 : ZMod 5775528169) ^ 1925176056 ≠ 1
    reduce_mod_char
    decide
  · change (14 : ZMod 5775528169) ^ 72 ≠ 1
    reduce_mod_char
    decide

private theorem prime415838028169 : Nat.Prime 415838028169 := by
  apply lucas_primality _ 23
  · change (23 : ZMod 415838028169) ^ 415838028168 = 1
    reduce_mod_char
  intro q hq hd
  rw [show 415838028169 - 1 = 2 * 2 * 2 * 3 * 3 * 5775528169 by decide] at hd
  simp only [hq.dvd_mul, Nat.dvd_prime (by norm_num : Nat.Prime 2),
    Nat.dvd_prime (by norm_num : Nat.Prime 3),
    Nat.dvd_prime prime5775528169, hq.ne_one, false_or] at hd
  rcases hd with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl)
  · change (23 : ZMod 415838028169) ^ 207919014084 ≠ 1
    reduce_mod_char
    decide
  · change (23 : ZMod 415838028169) ^ 207919014084 ≠ 1
    reduce_mod_char
    decide
  · change (23 : ZMod 415838028169) ^ 207919014084 ≠ 1
    reduce_mod_char
    decide
  · change (23 : ZMod 415838028169) ^ 138612676056 ≠ 1
    reduce_mod_char
    decide
  · change (23 : ZMod 415838028169) ^ 138612676056 ≠ 1
    reduce_mod_char
    decide
  · change (23 : ZMod 415838028169) ^ 72 ≠ 1
    reduce_mod_char
    decide

private theorem prime59048999999999 : Nat.Prime 59048999999999 := by
  apply lucas_primality _ 7
  · change (7 : ZMod 59048999999999) ^ 59048999999998 = 1
    reduce_mod_char
  intro q hq hd
  rw [show 59048999999999 - 1 = 2 * 71 * 415838028169 by decide] at hd
  simp only [hq.dvd_mul, Nat.dvd_prime (by norm_num : Nat.Prime 2),
    Nat.dvd_prime (by norm_num : Nat.Prime 71),
    Nat.dvd_prime prime415838028169, hq.ne_one, false_or] at hd
  rcases hd with ((rfl | rfl) | rfl)
  · change (7 : ZMod 59048999999999) ^ 29524499999999 ≠ 1
    reduce_mod_char
    decide
  · change (7 : ZMod 59048999999999) ^ 831676056338 ≠ 1
    reduce_mod_char
    decide
  · change (7 : ZMod 59048999999999) ^ 142 ≠ 1
    reduce_mod_char
    decide

private theorem prime118097999999999 : Nat.Prime 118097999999999 := by
  apply lucas_primality _ 13
  · change (13 : ZMod 118097999999999) ^ 118097999999998 = 1
    reduce_mod_char
  intro q hq hd
  rw [show 118097999999999 - 1 = 2 * 59048999999999 by decide] at hd
  simp only [hq.dvd_mul, Nat.dvd_prime (by norm_num : Nat.Prime 2),
    Nat.dvd_prime prime59048999999999, hq.ne_one, false_or] at hd
  rcases hd with (rfl | rfl)
  · change (13 : ZMod 118097999999999) ^ 59048999999999 ≠ 1
    reduce_mod_char
    decide
  · change (13 : ZMod 118097999999999) ^ 2 ≠ 1
    reduce_mod_char
    decide

theorem gap_9_100 (b d : ℤ) :
    (b+9)^5+d^5-b^5-(d+100)^5 ≠ -1 := by
  intro h
  have ht := prime_test 3 10 b d (-1) (by decide) (by decide) (by decide)
    (by norm_num; exact h) 1999988191 (by decide) prime1999988191
  exact (by decide : ¬ (10:ℤ) ∣ 1999988191+1) ht.1

theorem gap_25_144 (b d : ℤ) :
    (b+25)^5+d^5-b^5-(d+144)^5 ≠ 1 := by
  intro h
  have ht := prime_test 5 12 b d 1 (by decide) (by decide) (by decide)
    (by norm_num; exact h) 12381519719 (by decide) prime12381519719
  exact (by decide : ¬ (5:ℤ) ∣ 12381519719-1) ht.2.1

/-- Here 30 divides k+1. The descent is what rules out the zero remainder expression. -/
theorem gap_1_900 (b d : ℤ) :
    (b+1)^5+d^5-b^5-(d+900)^5 ≠ 1 := by
  intro h
  have ht := prime_test 1 30 b d 1 (by decide) (by decide) (by decide)
    (by norm_num; exact h) 118097999999999 (by decide) prime118097999999999
  exact ht.2.2.1.2 (by decide)

#print axioms gap_1_900
#print axioms factor_iff
#print axioms factor_lower_bound
#print axioms descent
#print axioms necessary
#print axioms prime_test
#print axioms gap_9_100
#print axioms gap_25_144
end SquareGap

