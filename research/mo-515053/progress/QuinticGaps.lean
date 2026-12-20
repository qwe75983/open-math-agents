import Mathlib

/-!
# Four signed fifth powers summing to 1: necessary gap restrictions
Lean 4.33.1. All four exclusions are OPEN.

See BalancedGaps.original_constraint for the balanced subcase.
See AllGaps.all_inputs for the general inequality.
See AppliedGaps.four_remaining and AppliedGaps.no_ray for applications.
The proof of the root problem would still require all four remaining exclusions.
-/


/-!
# mo-515053 · four open exclusion goals

Source: https://mathoverflow.net/questions/515053/
Registered statement by @shc261392. The congruences modulo 25 and 11
use observations from @ordinarybob (LeftToSolve note #754437).

The four goals are Reverse515053.excludeA, excludeB, excludeC, excludeD.
They are propositions, not established results. The theorem fourExclusions
checks that proving all four would settle nonexistence. The last theorem
exhibits a limitation of tests modulo any fixed integer.
-/


namespace Reverse515053

def Goal515053 : Prop :=
  ∃ a b x y : ℤ, a^5+b^5+x^5+y^5 = 1 ∧ 1 < |a*b*x*y|

end Reverse515053

/-!
Search partition for mo-515053. A successful ordered pair (a,b) belongs
to exactly one lane. No uniqueness assertion is made for permutations.
All finite computations below are reduced in the Lean kernel.
-/
namespace FifthPowers

def lanes : List (List ℤ) :=
  [[1,12], [0,2,5,11], [6,7,21,20], [26,27,25,30]]

def laneCount (t : ℤ) : ℕ :=
  (lanes.filter (fun lane => decide (t % 31 ∈ lane))).length

def powers31 : List ℤ := [0,1,5,6,25,26,30]
def sums31 : List ℤ := [0,1,2,4,5,6,7,10,11,12,19,20,21,24,25,26,27,29,30]

theorem residue31 (x : ℤ) : x^5 % 31 ∈ powers31 := by
  have h : x^5 % 31 = (x % 31)^5 % 31 :=
    Int.ModEq.pow 5 (show x ≡ x % 31 [ZMOD 31] from (Int.emod_emod x 31).symm)
  rw [h]
  have lo := Int.emod_nonneg x (by decide : (31 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 31)
  interval_cases x % 31 <;> decide

set_option maxHeartbeats 3000000 in
theorem pair31 (x y : ℤ) : (x^5 + y^5) % 31 ∈ sums31 := by
  have tab : ∀ i ∈ powers31, ∀ j ∈ powers31, (i+j) % 31 ∈ sums31 := by decide +kernel
  rw [Int.add_emod]
  exact tab _ (residue31 x) _ (residue31 y)

def powers41 : List ℤ := [0,1,3,9,14,27,32,38,40]
def sums41 : List ℤ := [0,1,2,3,4,5,6,8,9,10,11,12,13,14,15,17,18,23,24,26,27,28,29,30,31,32,33,35,36,37,38,39,40]

theorem residue41 (x : ℤ) : x^5 % 41 ∈ powers41 := by
  have h : x^5 % 41 = (x % 41)^5 % 41 :=
    Int.ModEq.pow 5 (show x ≡ x % 41 [ZMOD 41] from (Int.emod_emod x 41).symm)
  rw [h]
  have lo := Int.emod_nonneg x (by decide : (41 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 41)
  interval_cases x % 41 <;> decide

set_option maxHeartbeats 3000000 in
theorem pair41 (x y : ℤ) : (x^5 + y^5) % 41 ∈ sums41 := by
  have tab : ∀ i ∈ powers41, ∀ j ∈ powers41, (i+j) % 41 ∈ sums41 := by decide +kernel
  rw [Int.add_emod]
  exact tab _ (residue41 x) _ (residue41 y)

def powers61 : List ℤ := [0,1,11,13,14,21,29,32,40,47,48,50,60]
def sums61 : List ℤ := [0,1,2,3,7,8,10,11,12,13,14,15,16,18,19,20,21,22,24,25,26,27,28,29,30,31,32,33,34,35,36,37,39,40,41,42,43,45,46,47,48,49,50,51,53,54,58,59,60]

theorem residue61 (x : ℤ) : x^5 % 61 ∈ powers61 := by
  have h : x^5 % 61 = (x % 61)^5 % 61 :=
    Int.ModEq.pow 5 (show x ≡ x % 61 [ZMOD 61] from (Int.emod_emod x 61).symm)
  rw [h]
  have lo := Int.emod_nonneg x (by decide : (61 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 61)
  interval_cases x % 61 <;> decide

set_option maxHeartbeats 3000000 in
theorem pair61 (x y : ℤ) : (x^5 + y^5) % 61 ∈ sums61 := by
  have tab : ∀ i ∈ powers61, ∀ j ∈ powers61, (i+j) % 61 ∈ sums61 := by decide +kernel
  rw [Int.add_emod]
  exact tab _ (residue61 x) _ (residue61 y)

set_option maxHeartbeats 1500000 in
theorem uniqueLane (t : ℤ) (h : t % 31 ∈ sums31)
    (k : (1-t) % 31 ∈ sums31) : laneCount t = 1 := by
  have table : ∀ i ∈ sums31, (1-i) % 31 ∈ sums31 → laneCount i = 1 := by decide +kernel
  have he : (1 - t % 31) % 31 = (1 - t) % 31 :=
    Int.ModEq.sub (Int.ModEq.refl 1) (Int.emod_emod t 31)
  have hh := table _ h (he.symm ▸ k)
  unfold laneCount at *
  simpa only [Int.emod_emod] using hh

theorem coverage (a b x y : ℤ) (h : a^5 + b^5 + x^5 + y^5 = 1) :
    laneCount (1 - a^5 - b^5) = 1 ∧
    (1 - a^5 - b^5) % 41 ∈ sums41 ∧ (1 - a^5 - b^5) % 61 ∈ sums61 := by
  rw [show 1 - a^5 - b^5 = x^5+y^5 by omega]
  refine ⟨uniqueLane _ (pair31 x y) ?_, pair41 x y, pair61 x y⟩
  rw [show 1 - (x^5+y^5) = a^5+b^5 by omega]
  exact pair31 a b

/-- P can record a height interval, ordering restrictions, or other constraints. -/
def region (P : ℤ → ℤ → ℤ → ℤ → Prop) (L : List ℤ) : Prop :=
  ∃ a b x y : ℤ, P a b x y ∧ a^5+b^5+x^5+y^5 = 1 ∧
    (1-a^5-b^5) % 31 ∈ L ∧ (1-a^5-b^5) % 41 ∈ sums41 ∧ (1-a^5-b^5) % 61 ∈ sums61

theorem splitSearch (P : ℤ → ℤ → ℤ → ℤ → Prop) :
    (∃ a b x y : ℤ, P a b x y ∧ a^5+b^5+x^5+y^5 = 1) ↔
    region P [1,12] ∨ region P [0,2,5,11] ∨
    region P [6,7,21,20] ∨ region P [26,27,25,30] := by
  have back : ∀ L, region P L → ∃ a b x y : ℤ, P a b x y ∧ a^5+b^5+x^5+y^5 = 1 := by
    rintro _ ⟨a,b,x,y,hp,he,_⟩
    exact ⟨a,b,x,y,hp,he⟩
  constructor
  · rintro ⟨a,b,x,y,hp,he⟩
    obtain ⟨hu,hi,hj⟩ := coverage a b x y he
    have mem : ∃ L ∈ lanes, (1-a^5-b^5) % 31 ∈ L := by
      unfold laneCount at hu
      generalize hf : lanes.filter (fun l => decide ((1-a^5-b^5) % 31 ∈ l)) = ls at hu
      cases ls with
      | nil => simp at hu
      | cons L ls =>
        have hL : L ∈ L :: ls := by simp
        rw [← hf] at hL
        obtain ⟨hm,ht⟩ := List.mem_filter.mp hL
        exact ⟨L, hm, of_decide_eq_true ht⟩
    obtain ⟨L, hL, ht⟩ := mem
    have good : region P L := ⟨a,b,x,y,hp,he,ht,hi,hj⟩
    simp only [lanes, List.mem_cons, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · exact Or.inl good
    · exact Or.inr (Or.inl good)
    · exact Or.inr (Or.inr (Or.inl good))
    · exact Or.inr (Or.inr (Or.inr good))
  · rintro (h|h|h|h) <;> exact back _ h

end FifthPowers

namespace Reverse515053
open FifthPowers

private theorem residue5 (n : ℤ) :
    5 ∣ n ∨ n^5 % 25 = 1 ∨ n^5 % 25 = 7 ∨ n^5 % 25 = 18 ∨ n^5 % 25 = 24 := by
  have he : n ^ 5 % 25 = (n % 25)^5 % 25 :=
    Int.ModEq.pow 5 (show n ≡ n % 25 [ZMOD 25] from (Int.emod_emod n 25).symm)
  rw [he]
  have lo := Int.emod_nonneg n (by decide : (25 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 25)
  generalize h : n % 25 = z at lo hi ⊢
  interval_cases z <;> norm_num <;> omega

private theorem residue11 (n : ℤ) :
    11 ∣ n ∨ n^5 % 11 = 1 ∨ n^5 % 11 = 10 := by
  have he : n ^ 5 % 11 = (n % 11)^5 % 11 :=
    Int.ModEq.pow 5 (show n ≡ n % 11 [ZMOD 11] from (Int.emod_emod n 11).symm)
  rw [he]
  have lo := Int.emod_nonneg n (by decide : (11 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 11)
  generalize h : n % 11 = z at lo hi ⊢
  interval_cases z <;> norm_num
  omega

set_option maxHeartbeats 1200000 in
theorem sieves (a b x y : ℤ) (e : a^5+b^5+x^5+y^5 = 1) :
    (5 ∣ a ∨ 5 ∣ b ∨ 5 ∣ x ∨ 5 ∣ y) ∧ (11 ∣ a ∨ 11 ∣ b ∨ 11 ∣ x ∨ 11 ∣ y) := by
  constructor
  · have := residue5 a
    have := residue5 b
    have := residue5 x
    have := residue5 y
    omega
  · have := residue11 a
    have := residue11 b
    have := residue11 x
    have := residue11 y
    omega

theorem pair_id (x y : ℤ) :
    5*(x^2+y^2)^2 = (x+y)^4 + 4*(x^4-x^3*y+x^2*y^2-x*y^3+y^4) := by ring

theorem no_unit (a b : ℤ) (hab : a*b ≠ 0) (h : a^5+b^5=1) : False := by
  let q := a^4-a^3*b+a^2*b^2-a*b^3+b^4
  have hm : (a+b)*q=1 := by unfold q; linear_combination h
  have hs : (a+b)^2=1 := by
    rw [sq_eq_one_iff]
    exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨q,hm.symm⟩)
  have hu : q=1 ∨ q= -1 := Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨a+b,by rw [mul_comm,hm]⟩)
  have ha : 1 ≤ a^2 := by have : a ≠ 0 := left_ne_zero_of_mul hab; nlinarith [sq_pos_of_ne_zero this]
  have hb : 1 ≤ b^2 := by have : b ≠ 0 := right_ne_zero_of_mul hab; nlinarith [sq_pos_of_ne_zero this]
  have he : 5*(a^2+b^2)^2 = (a+b)^4 + 4*q := pair_id a b
  rw [show (a+b)^4 = 1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs,one_pow]] at he
  rcases hu with hq | hq <;> nlinarith [sq_nonneg (a^2+b^2-2)]

theorem fifth_mod (x : ℤ) : x^5 % 30 = x % 30 := by
  have he : x^5 % 30 = (x%30)^5 % 30 :=
    Int.ModEq.pow 5 (show x ≡ x % 30 [ZMOD 30] from (Int.emod_emod x 30).symm)
  rw [he]
  have lo := Int.emod_nonneg x (by decide : (30 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 30)
  interval_cases x % 30 <;> norm_num

def F (s d : ℤ) := s * (s^4 + 10*s^2*d^2 + 5*d^4)

theorem abs_pair (a b : ℤ) : F |a+b| |a-b| = 16 * |a^5+b^5| := by
  have hid : 16 * (a^5+b^5) = (a+b)*((a+b)^4 + 10*(a+b)^2*(a-b)^2 + 5*(a-b)^4) := by ring
  have h := congrArg abs hid
  rw [abs_mul, abs_of_pos (by decide : (0:ℤ) < 16), abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (a+b)^4 + 10*(a+b)^2*(a-b)^2 + 5*(a-b)^4)] at h
  unfold F
  rw [sq_abs, sq_abs, show (4:ℕ) = 2*2 by decide, pow_mul, pow_mul |a-b|,
      sq_abs, sq_abs]
  rw [← pow_mul, ← pow_mul]
  exact h.symm

private theorem gap (s t d e : ℤ) (hs : 1 ≤ s) (hst : s < t)
    (hd : 0 ≤ d) (hde : d ≤ e) : F s d + 31 ≤ F t e := by
  have hpow : s^5+31 ≤ t^5 := by
    calc
      _ ≤ (s+1)^5 := by
        have hk : 0 ≤ s-1 := by omega
        have hall : 0 ≤ (s-1)*(5*(s-1)^3 + 30*(s-1)^2 + 70*(s-1) + 75) := by positivity
        linarith
      _ ≤ t^5 := by
        gcongr
        omega
  have ht : 0 ≤ t := by omega
  have hc : 10*s^3*d^2 + 5*s*d^4 ≤ 10*t^3*e^2 + 5*t*e^4 := by gcongr
  unfold F
  linarith

def Crossed (a b x y : ℤ) : Prop :=
  (|a+b| < |x+y| ∧ |x-y| < |a-b|) ∨
  (|x+y| < |a+b| ∧ |a-b| < |x-y|)

theorem crossed (a b x y : ℤ) (h : a^5+b^5+x^5+y^5=1)
    (hp : 1 < |a*b*x*y|) : Crossed a b x y := by
  have hn : a*b*x*y ≠ 0 := by intro e; simp [e] at hp
  have hab := left_ne_zero_of_mul (left_ne_zero_of_mul hn)
  have hxy := mul_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hn))
    (right_ne_zero_of_mul hn)
  have hu : 1 ≤ |a+b| := by
    by_contra bad
    have := abs_le.mp (show |a+b| ≤ 0 by omega)
    have e : b = -a := by omega
    rw [e] at h
    exact no_unit x y hxy (by linear_combination h)
  have hv : 1 ≤ |x+y| := by
    by_contra bad
    have := abs_le.mp (show |x+y| ≤ 0 by omega)
    have e : y = -x := by omega
    rw [e] at h
    exact no_unit a b hab (by linear_combination h)
  have ne : |a+b| ≠ |x+y| := by
    have := fifth_mod a
    have := fifth_mod b
    have := fifth_mod x
    have := fifth_mod y
    intro eq
    rcases abs_eq_abs.mp eq with eq | eq <;> omega
  rcases lt_or_gt_of_ne ne with hlt | hgt
  · left
    refine ⟨hlt, ?_⟩
    by_contra! bad
    have step := gap _ _ _ _ hu hlt (abs_nonneg _) bad
    rw [abs_pair, abs_pair, abs_eq_max_neg, abs_eq_max_neg] at step
    omega
  · right
    refine ⟨hgt, ?_⟩
    by_contra! bad
    have step := gap _ _ _ _ hv hgt (abs_nonneg _) bad
    rw [abs_pair, abs_pair, abs_eq_max_neg, abs_eq_max_neg] at step
    omega

def Eligible (a b x y : ℤ) : Prop :=
  1 < |a*b*x*y| ∧ 5 ∣ a ∧ 11 ∣ a*b ∧ Crossed a b x y

def Normalized : Prop := ∃ a b x y : ℤ, Eligible a b x y ∧ a^5+b^5+x^5+y^5=1

private theorem ordered (a b x y : ℤ) (h5 : 5 ∣ a) (h11 : 11 ∣ a*b)
    (h : a^5+b^5+x^5+y^5=1) (hp : 1 < |a*b*x*y|) : Normalized :=
  ⟨a,b,x,y,⟨hp,h5,h11,crossed a b x y h hp⟩,h⟩

private theorem select11 (a b x y : ℤ) (h5 : 5 ∣ a)
    (h : a^5+b^5+x^5+y^5 = 1) (hn : 1 < |a*b*x*y|) : Normalized := by
  rcases (sieves a b x y h).2 with ha | hb | hx | hy
  · exact ordered a b x y h5 (dvd_mul_of_dvd_left ha b) h hn
  · exact ordered a b x y h5 (dvd_mul_of_dvd_right hb a) h hn
  · apply ordered a x b y h5 (dvd_mul_of_dvd_right hx a)
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hn
  · apply ordered a y b x h5 (dvd_mul_of_dvd_right hy a)
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hn

theorem necessary (a b x y : ℤ) (h : a^5+b^5+x^5+y^5 = 1)
    (hp : 1 < |a*b*x*y|) : Normalized := by

  rcases (sieves a b x y h).1 with ha | hb | hx | hy
  · exact select11 a b x y ha h hp
  · apply select11 b a x y hb
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hp
  · apply select11 x a b y hx
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hp
  · apply select11 y a b x hy
    · linear_combination h
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using hp

theorem ordered_iff : Goal515053 ↔ Normalized := by
  constructor
  · rintro ⟨a,b,x,y,h,hp⟩
    exact necessary a b x y h hp
  · rintro ⟨a,b,x,y,hel,h⟩
    exact ⟨a,b,x,y,h,hel.1⟩

def Exclude (L : List ℤ) : Prop := ¬ region Eligible L

/-- Open task A. -/
def excludeA : Prop := Exclude [1,12]
/-- Open task B. -/
def excludeB : Prop := Exclude [0,2,5,11]
/-- Open task C. -/
def excludeC : Prop := Exclude [6,7,21,20]
/-- Open task D. -/
def excludeD : Prop := Exclude [26,27,25,30]

theorem fourExclusions : (¬ Goal515053) ↔
    excludeA ∧ excludeB ∧ excludeC ∧ excludeD := by
  rw [ordered_iff]
  unfold Normalized
  rw [splitSearch]
  simp only [excludeA, excludeB, excludeC, excludeD, Exclude, not_or]

end Reverse515053

namespace Reverse515053
open FifthPowers

/-- A false positive even after applying the indicated global and modular tests. -/
def FalsePositive (m : ℤ) (L : List ℤ) : Prop :=
  ∃ a b x y : ℤ, Eligible a b x y ∧
    1 < a ∧ a < -y ∧ -y < -b ∧ -b < x ∧
    (1-a^5-b^5) % 31 ∈ L ∧
    (1-a^5-b^5) % 41 ∈ sums41 ∧ (1-a^5-b^5) % 61 ∈ sums61 ∧
    a^5+b^5+x^5+y^5 ≡ 1 [ZMOD m] ∧ 1 < a^5+b^5+x^5+y^5

private theorem remainder (M k p : ℤ) (hp : p ∣ M) :
    1-M^5-(k-4*M)^5 ≡ 1-k^5 [ZMOD p] := by
  have h := Int.modEq_zero_iff_dvd.mpr hp
  have hb := (Int.ModEq.refl k).sub (h.mul_left 4)
  have hu := ((Int.ModEq.refl 1).sub (h.pow 5)).sub (hb.pow 5)
  simpa using hu

private theorem falseFamily (m k : ℤ) (hm : 0 < m) (hk : 0 < k) (hk' : k ≤ 31)
    (L : List ℤ) (hl : (1-k^5) % 31 ∈ L) : FalsePositive m L := by
  let M : ℤ := 4264205*m
  have hM : 100 ≤ M := by unfold M; omega
  have h5 : 5 ∣ M := by unfold M; omega
  have h11 : 11 ∣ M := by unfold M; omega
  have h31 : 31 ∣ M := by unfold M; omega
  have h41 : 41 ∣ M := by unfold M; omega
  have h61 : 61 ∣ M := by unfold M; omega
  have h : M ≡ 0 [ZMOD m] := Int.modEq_zero_iff_dvd.mpr ⟨4264205, mul_comm _ _⟩
  refine ⟨M, k-4*M, 5*M+1, -(3*M+k), ?_, by omega, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, h5, dvd_mul_of_dvd_left h11 _, Or.inr ?_⟩
    · have nz : M*(k-4*M)*(5*M+1)*(-(3*M+k)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
      have hd := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5
        (k-4*M)) (5*M+1)) (-(3*M+k))
      rw [abs_eq_max_neg]
      omega
    · simp only [abs_eq_max_neg]
      constructor <;> omega
  · rw [show (1-M^5-(k-4*M)^5) % 31 = (1-k^5) % 31 from remainder M k 31 h31]
    exact hl
  · rw [show (1-M^5-(k-4*M)^5) % 41 = (1-k^5) % 41 from remainder M k 41 h41]
    rw [show 1-k^5=(1:ℤ)^5+(-k)^5 by ring]
    exact pair41 1 (-k)
  · rw [show (1-M^5-(k-4*M)^5) % 61 = (1-k^5) % 61 from remainder M k 61 h61]
    rw [show 1-k^5=(1:ℤ)^5+(-k)^5 by ring]
    exact pair61 1 (-k)
  · have hb := (Int.ModEq.refl k).sub (h.mul_left 4)
    have hx := (h.mul_left 5).add_right 1
    have hy := ((h.mul_left 3).add_right k).neg
    have ht := (((h.pow 5).add (hb.pow 5)).add (hx.pow 5)).add (hy.pow 5)
    convert ht using 1
    ring
  · have e1 : (4*M-k)^5 ≤ (4*M)^5 := by gcongr <;> omega
    have e2 : (3*M+k)^5 ≤ (4*M)^5 := by
      gcongr
      omega
    have e3 : (5*M)^5 ≤ (5*M+1)^5 := by
      gcongr
      omega
    have e4 : (1:ℤ)^5 ≤ M^5 := by
      gcongr
      omega
    linarith

theorem allLanesSurvive (m : ℤ) (hm : 0 < m) :
    FalsePositive m [1,12] ∧ FalsePositive m [0,2,5,11] ∧
    FalsePositive m [6,7,21,20] ∧ FalsePositive m [26,27,25,30] :=
  ⟨falseFamily m 31 hm (by decide) (by decide) _ (by decide),
   falseFamily m 2 hm (by decide) (by decide) _ (by decide),
   falseFamily m 3 hm (by decide) (by decide) _ (by decide),
   falseFamily m 11 hm (by decide) (by decide) _ (by decide)⟩

end Reverse515053

/-! Four-coordinate descent, absolute gaps and lower power moments. -/
namespace FifthMoments

def m (a b c d e : ℤ) (k : ℕ) := a^k - b^k - c^k + e*d^k

private theorem step1 {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (prev : m a b c d e 2 ≤ 0) : m a b c d e 1 < 0 := by
  have hb : 1 ≤ b := by omega
  have hgap : 1 ≤ a-b := by omega
  have hf : 0 ≤ c-d := by omega
  have hdc : d^1 ≤ c^1 := by gcongr
  have left : 1 ≤ 1*b^0*(a-b)^2 := by
    have h1 : (1:ℤ)^0 ≤ b^0 := by gcongr
    have h2 : (1:ℤ)^2 ≤ (a-b)^2 := by gcongr
    nlinarith only [h1,h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have right : 0 ≤ 1*d^0*(c-d)^2 := by positivity
  have offset := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdc)
  have plus : 0 ≤ d^1 * (2*b-1*d) :=
    mul_nonneg (by positivity) (by omega)
  by_contra! bad
  have hm := mul_nonneg (show 0 ≤ b by omega) bad
  unfold m at hm prev
  rcases he with rfl | rfl <;> linarith only [hm,prev,left,right,offset,plus]

private theorem step2 {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (prev : m a b c d e 3 ≤ 0) : m a b c d e 2 < 0 := by
  have hb : 1 ≤ b := by omega
  have hgap : 1 ≤ a-b := by omega
  have hf : 0 ≤ c-d := by omega
  have hdc : d^2 ≤ c^2 := by gcongr
  have left : 3 ≤ 3*b^1*(a-b)^2 := by
    have h1 : (1:ℤ)^1 ≤ b^1 := by gcongr
    have h2 : (1:ℤ)^2 ≤ (a-b)^2 := by gcongr
    nlinarith only [h1,h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have rest : 0 ≤ 2*b^0*(a-b)^3 := by positivity
  have right : 0 ≤ 3*d^1*(c-d)^2 + 1*d^0*(c-d)^3 := by positivity
  have offset := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdc)
  have plus : 0 ≤ d^2 * (3*b-2*d) :=
    mul_nonneg (by positivity) (by omega)
  by_contra! bad
  have hm := mul_nonneg (show 0 ≤ b by omega) bad
  unfold m at hm prev
  rcases he with rfl | rfl <;> linarith only [hm,prev,left,rest,right,offset,plus]

private theorem step3 {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (prev : m a b c d e 4 ≤ 0) : m a b c d e 3 < 0 := by
  have hb : 1 ≤ b := by omega
  have hgap : 1 ≤ a-b := by omega
  have hf : 0 ≤ c-d := by omega
  have hdc : d^3 ≤ c^3 := by gcongr
  have left : 6 ≤ 6*b^2*(a-b)^2 := by
    have h1 : (1:ℤ)^2 ≤ b^2 := by gcongr
    have h2 : (1:ℤ)^2 ≤ (a-b)^2 := by gcongr
    nlinarith only [h1,h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have rest : 0 ≤ 8*b^1*(a-b)^3 + 3*b^0*(a-b)^4 := by positivity
  have right : 0 ≤ 6*d^2*(c-d)^2 + 4*d^1*(c-d)^3 + 1*d^0*(c-d)^4 := by positivity
  have offset := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdc)
  have plus : 0 ≤ d^3 * (4*b-3*d) :=
    mul_nonneg (by positivity) (by omega)
  by_contra! bad
  have hm := mul_nonneg (show 0 ≤ b by omega) bad
  unfold m at hm prev
  rcases he with rfl | rfl <;> linarith only [hm,prev,left,rest,right,offset,plus]

private theorem step4 {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (prev : m a b c d e 5 ≤ 1) : m a b c d e 4 < 0 := by
  have hb : 1 ≤ b := by omega
  have hgap : 1 ≤ a-b := by omega
  have hf : 0 ≤ c-d := by omega
  have hdc : d^4 ≤ c^4 := by gcongr
  have left : 10 ≤ 10*b^3*(a-b)^2 := by
    have h1 : (1:ℤ)^3 ≤ b^3 := by gcongr
    have h2 : (1:ℤ)^2 ≤ (a-b)^2 := by gcongr
    nlinarith only [h1,h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have rest : 0 ≤ 20*b^2*(a-b)^3 + 15*b^1*(a-b)^4 + 4*b^0*(a-b)^5 := by positivity
  have right : 0 ≤ 10*d^3*(c-d)^2 + 10*d^2*(c-d)^3 + 5*d^1*(c-d)^4 + 1*d^0*(c-d)^5 := by positivity
  have offset := mul_nonneg (sub_nonneg.mpr hbc) (sub_nonneg.mpr hdc)
  have plus : 0 ≤ d^4 * (5*b-4*d) :=
    mul_nonneg (by positivity) (by omega)
  by_contra! bad
  have hm := mul_nonneg (show 0 ≤ b by omega) bad
  unfold m at hm prev
  rcases he with rfl | rfl <;> linarith only [hm,prev,left,rest,right,offset,plus]

theorem lower_moments {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (h : m a b c d e 5 ≤ 1) :
    m a b c d e 1 < 0 ∧ m a b c d e 2 < 0 ∧
    m a b c d e 3 < 0 ∧ m a b c d e 4 < 0 := by
  have h4 := step4 hab hbc hcd hd he h
  have h3 := step3 hab hbc hcd hd he h4.le
  have h2 := step2 hab hbc hcd hd he h3.le
  exact ⟨step1 hab hbc hcd hd he h2.le,h2,h3,h4⟩

theorem shift {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (h : m a b c d e 5 ≤ 1) (t : ℤ) (ht : 1 ≤ t) :
    m (a+t) (b+t) (c+t) (d+t) e 5 ≤ 1 - (5*t + 10*t^2 + 10*t^3 + 5*t^4) := by
  obtain ⟨h1,h2,h3,h4⟩ := lower_moments hab hbc hcd hd he h
  have hc : 0 ≤ (1-e)*t^5 := mul_nonneg (by omega) (by positivity)
  have hA := mul_le_mul_of_nonneg_right (show m a b c d e 1 ≤ -1 by omega) (show 0 ≤ t^4 by positivity)
  have hB := mul_le_mul_of_nonneg_right (show m a b c d e 2 ≤ -1 by omega) (show 0 ≤ t^3 by positivity)
  have hC := mul_le_mul_of_nonneg_right (show m a b c d e 3 ≤ -1 by omega) (show 0 ≤ t^2 by positivity)
  have hD := mul_le_mul_of_nonneg_right (show m a b c d e 4 ≤ -1 by omega) (show 0 ≤ t by omega)
  unfold m at h hA hB hC hD ⊢
  linarith only [h,hA,hB,hC,hD,hc]

theorem no_second_hit {a b c d e : ℤ}
    (hab : b < a) (hbc : c ≤ b) (hcd : d ≤ c) (hd : 1 ≤ d) (he : e=1 ∨ e= -1)
    (h : m a b c d e 5 ≤ 1) (t : ℤ) (ht : 1 ≤ t) :
    m (a+t) (b+t) (c+t) (d+t) e 5 ≤ -29 := by
  have hb := shift hab hbc hcd hd he h t ht
  have h2 : (1:ℤ)^2 ≤ t^2 := by gcongr
  have h3 : (1:ℤ)^3 ≤ t^3 := by gcongr
  have h4 : (1:ℤ)^4 ≤ t^4 := by gcongr
  linarith

end FifthMoments

/-!
The balanced linear sum case for four signed fifth powers.
The principal goal here is to force a quadratic disparity of the gaps.
-/
namespace BalancedGaps

def R (p q n : ℤ) : ℤ :=
  let P := p*q
  let S := p^2+q^2
  (-4)*P^2+4*P*S*n+4*P*n^3+12*P*n-S^2-6*S*n^2-2*S-n^4-2*n^2+51

def Delta (p q n : ℤ) : ℤ :=
  let g := 4*p*q-n
  500*(p^2+q^2)-100*g*n-16*g^2-75

theorem transform (a b c d : ℤ) (hl : a+d+1=b+c)
    (he : a^5+d^5+1=b^5+c^5) :
    R (2*(a-b)+1) (2*(a-c)+1) (2*(b+c)-1) = 0 := by
  have hd : d=b+c-a-1 := by omega
  subst d
  unfold R
  dsimp only
  apply mul_left_cancel₀ (show (5:ℤ) ≠ 0 by decide)
  linear_combination 256 * he

def residueCheck (p q n : ZMod 9) : Prop :=
  let P := p*q
  let S := p^2+q^2
  let g := 4*p*q-n
  (-4*P^2+4*P*S*n+4*P*n^3+12*P*n-S^2-6*S*n^2-2*S-n^4-2*n^2+51 = 0) →
  let D := 500*S-100*g*n-16*g^2-75
  D ≠ 1 ∧ D ≠ 129

private theorem modNine (p q n : ℤ) (he : R p q n = 0) :
    Delta p q n ≠ 1 ∧ Delta p q n ≠ 129 := by
  have tab : ∀ a b c : ZMod 9, residueCheck a b c := by
    unfold residueCheck
    decide +kernel
  have he' := congrArg (fun z : ℤ => (z : ZMod 9)) he
  unfold R at he'
  dsimp only at he'
  push_cast at he'
  have test := tab p q n he'
  constructor
  · intro e
    have hh := congrArg (fun z : ℤ => (z : ZMod 9)) e
    unfold Delta at hh
    dsimp only at hh
    push_cast at hh
    exact test.1 hh
  · intro e
    have hh := congrArg (fun z : ℤ => (z : ZMod 9)) e
    unfold Delta at hh
    dsimp only at hh
    push_cast at hh
    exact test.2 hh

private theorem modTwentyFive (p q n : ℤ) :
    Delta p q n ≠ 33 ∧ Delta p q n ≠ 65 ∧ Delta p q n ≠ 97 := by
  have tab : ∀ z : ZMod 25, -16*z^2 ≠ 33 ∧ -16*z^2 ≠ 65 ∧ -16*z^2 ≠ 97 := by decide +kernel
  let g := 4*p*q-n
  have hh : Delta p q n = 25*(20*(p^2+q^2)-4*g*n-3)+(-16*g^2) := by unfold Delta g; ring
  have hmod : ((Delta p q n : ℤ) : ZMod 25) = -16*(g : ZMod 25)^2 := by
    rw [hh]
    push_cast
    rw [show (25 : ZMod 25)=0 by decide]
    ring
  have test := tab g
  refine ⟨?_,?_,?_⟩
  · intro e; rw [e] at hmod; push_cast at hmod; exact test.1 hmod.symm
  · intro e; rw [e] at hmod; push_cast at hmod; exact test.2.1 hmod.symm
  · intro e; rw [e] at hmod; push_cast at hmod; exact test.2.2 hmod.symm

private theorem odd_sq (z : ℤ) (hz : z%2=1) : z^2%8=1 := by
  have hh : z^2 % 8 = (z%8)^2 % 8 :=
    Int.ModEq.pow 2 (show z ≡ z%8 [ZMOD 8] from (Int.emod_emod z 8).symm)
  rw [hh]
  have hi : z%8=1 ∨ z%8=3 ∨ z%8=5 ∨ z%8=7 := by omega
  rcases hi with h|h|h|h <;> rw [h] <;> norm_num

theorem delta_lower (p q n : ℤ) (hp : p%2=1) (hq : q%2=1) (hn : n%2=1)
    (he : R p q n = 0) (hpos : 0 < Delta p q n) : 161 ≤ Delta p q n := by
  have hg : (4*p*q-n)%2=1 := by rw [mul_assoc]; omega
  have h1 := odd_sq p hp
  have h2 := odd_sq q hq
  have h3 := odd_sq n hn
  have h4 := odd_sq _ hg
  have h5 : p*q*n%2=1 := by rw [Int.mul_emod,Int.mul_emod p q,hp,hq,hn]; norm_num
  have h6 : Delta p q n % 32 = 1 := by
    have e : Delta p q n = 500*(p^2+q^2)-400*(p*q*n)+100*n^2-16*(4*p*q-n)^2-75 := by
      unfold Delta; ring
    rw [e]
    omega
  obtain ⟨a,b⟩ := modNine p q n he
  obtain ⟨c,d,e⟩ := modTwentyFive p q n
  omega

end BalancedGaps

namespace BalancedGaps

def K (n g S : ℤ) := (50*n-4*g)^2 + 500*S +1075
def E (n g : ℤ) := 4800*g^3*n - 256*g^4 + 547500*g*n - 80900*g^2 + 12669375

theorem certificate (p q n : ℤ) (he : R p q n = 0) :
    Delta p q n * K n (4*p*q-n) (p^2+q^2) = E n (4*p*q-n) := by
  unfold R at he
  unfold Delta K E
  dsimp only at he ⊢
  linear_combination -250000 * he

theorem main_relation (p q n g S : ℤ) (he : R p q n = 0)
    (eg : g=4*p*q-n) (es : S=p^2+q^2) :
    4*g*n^3 + 4*S*g*n + 10*g*n + 3*n^2 + 204 =
      4*S^2 + 20*S*n^2 + 8*S + g^2 := by
  subst g S
  unfold R at he
  dsimp only at he
  linear_combination 4 * he

theorem basic_bounds (p q n g S : ℤ) (hp : 3 ≤ p) (hq : p ≤ q)
    (hn : p+q+5 ≤ n) (eg : g=4*p*q-n) (es : S=p^2+q^2) (he : R p q n = 0) :
    0 < g ∧ g*n < 5*S ∧ g < 5*n := by
  have h := main_relation p q n g S he eg es
  have hS : 18 ≤ S := by nlinarith [sq_nonneg (p-3),sq_nonneg (q-3)]
  have hn' : 11 ≤ n := by omega
  have gn : 0 < g := by
    by_contra! hneg
    have hg1 := mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ n^3 by positivity)
    have hg2 := mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ S*n by positivity)
    have hg3 := mul_nonpos_of_nonpos_of_nonneg hneg (show 0 ≤ n by omega)
    have hc := mul_le_mul_of_nonneg_right hS (sq_nonneg n)
    nlinarith only [h,hS,hg1,hg2,hg3,hc,sq_nonneg S,sq_nonneg g,sq_nonneg n,
      show (121:ℤ) ≤ n^2 by nlinarith]
  have hgs : g ≤ 2*S := by nlinarith [sq_nonneg (p-q)]
  have small : g*n < 5*S := by
    by_contra! hl
    have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg n)
    have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ S by omega)
    have h3 := pow_le_pow_left₀ gn.le hgs 2
    nlinarith only [h,h1,h2,h3,hl,hS,sq_nonneg S,sq_nonneg n]
  have gs : g < 5*n := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ n by omega)
    nlinarith [mul_nonneg (show 0 ≤ p by omega) (show 0 ≤ q by omega),
      sq_nonneg (n-p-q), mul_nonneg (show 0 ≤ n-p-q by omega) (show 0 ≤ p+q by omega)]
  exact ⟨gn,small,gs⟩

theorem positive (p q n g S : ℤ) (_hn : 11 ≤ n) (hg : 0 < g) (hgs : g < 5*n)
    (es : 18 ≤ S) (hE : Delta p q n * K n g S = E n g) :
    0 < Delta p q n := by
  have h1 : 0 < g^3*(4800*n-256*g) := mul_pos (by positivity) (by omega)
  have h2 : 0 < g*(547500*n-80900*g) := mul_pos hg (by omega)
  have h3 : 0 < E n g := by unfold E; linarith only [h1,h2]
  have hk : 0 < K n g S := by unfold K; positivity
  exact pos_of_mul_pos_left (hE.symm ▸ h3 : 0 < Delta p q n * K n g S) hk.le

end BalancedGaps

namespace BalancedGaps

private theorem bootstrap (p q n g : ℤ) (hp : 3 ≤ p) (hq : p ≤ q)
    (hn : p+q+5 ≤ n) (eg : g=4*p*q-n) (hg : 0 < g)
    (hl : g*n < 5*(p^2+q^2)) :
    7*p*q ≤ 2*n ∧ g*p ≤ 3*q ∧ 10*g ≤ n ∧ 32 ≤ n := by
  have pq := mul_le_mul_of_nonneg_left hq (show 0 ≤ p by omega)
  have hq' : 0 < q := by omega
  have hn' : 11 ≤ n := by omega
  have h1 : g < 5*q := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ n by omega)
    nlinarith only [hl,pq,mul_le_mul_of_nonneg_right hn hq'.le,hq']
  have h2 : 7*q ≤ n := by nlinarith only [eg,h1,mul_le_mul_of_nonneg_right hp hq'.le]
  have h3 : 7*g < 10*q := by
    apply lt_of_mul_lt_mul_right _ hq'.le
    nlinarith only [hl,pow_le_pow_left₀ (show 0 ≤ p by omega) hq 2,
      mul_le_mul_of_nonneg_right h2 hg.le]
  have h4 : 7*p*q ≤ 2*n := by
    nlinarith only [h3,eg,mul_le_mul_of_nonneg_right hp hq'.le,hq']
  have h5 : g*p ≤ 3*q := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith only [mul_le_mul_of_nonneg_right h4 hg.le,hl,
      pow_le_pow_left₀ (show 0 ≤ p by omega) hq 2,sq_nonneg q]
  have h6 : g ≤ q := by nlinarith only [h5,mul_le_mul_of_nonneg_right hp hg.le]
  have h7 : 21*q ≤ 2*n := by
    nlinarith only [h4,mul_le_mul_of_nonneg_right hp hq'.le]
  exact ⟨h4,h5,by omega,by omega⟩

private theorem extreme (p q n g : ℤ) (hp : 3 ≤ p) (hq : 5*p ≤ q)
    (eg : g=4*p*q-n) (hg : 0 < g) (hl : g*n < 5*(p^2+q^2))
    (h4 : 7*p*q ≤ 2*n) (hs : q ≤ 10*p^2) :
    24*g ≤ n ∧ g^3 ≤ 73*n := by
  have hp' : 0 < p := by omega
  have hq' : 0 < q := by omega
  have hr : (5*p)^2 ≤ q^2 := pow_le_pow_left₀ (by omega) hq 2
  have h1 : 2*g*p ≤ 3*q := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith only [hl,hr,mul_le_mul_of_nonneg_right h4 hg.le,sq_nonneg q]
  have h2 : 2*g ≤ q := by nlinarith only [h1,mul_le_mul_of_nonneg_right hp hg.le]
  have h3 : 19*p*q ≤ 5*n := by
    nlinarith only [eg,h2,mul_le_mul_of_nonneg_right hp hq'.le,hq']
  have h5 : 5*g*p ≤ 7*q := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith only [hl,hr,mul_le_mul_of_nonneg_right h3 hg.le,sq_nonneg q]
  have h6 : 15*g ≤ 7*q := by nlinarith only [h5,mul_le_mul_of_nonneg_right hp hg.le]
  have h7 : 57*q ≤ 5*n := by
    nlinarith only [h3,mul_le_mul_of_nonneg_right hp hq'.le]
  refine ⟨by omega,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < p^3 by positivity)
  have cub := pow_le_pow_left₀ (show 0 ≤ 5*g*p by positivity) h5 3
  have range := pow_le_pow_left₀ hq'.le hs 2
  have scale := mul_le_mul_of_nonneg_right h3 (show 0 ≤ p^3 by positivity)
  linarith only [cub,scale,mul_le_mul_of_nonneg_right range hq'.le,
    show 0 ≤ q*p^4 by positivity]

theorem quadratic_gap (p q n : ℤ) (hp : 3 ≤ p) (hq : p ≤ q)
    (hn : p+q+5 ≤ n) (op : p%2=1) (oq : q%2=1) (on' : n%2=1)
    (he : R p q n = 0) : 10*p^2 < q := by
  let g := 4*p*q-n
  let S := p^2+q^2
  have hs : 18 ≤ S := by unfold S; nlinarith [sq_nonneg (p-3),sq_nonneg (q-3)]
  obtain ⟨hg,hl,hgs⟩ := basic_bounds p q n g S hp hq hn rfl rfl he
  obtain ⟨h4,h5,h6,h7⟩ := bootstrap p q n g hp hq hn rfl hg hl
  have hE : Delta p q n * K n g S = E n g := certificate p q n he
  have hpos := positive p q n g S (by omega) hg hgs hs hE
  have hD := delta_lower p q n op oq on' he hpos
  have hK : 2401*n^2 ≤ K n g S := by
    have hh : 49*n ≤ 50*n-4*g := by omega
    unfold K
    nlinarith only [hs,pow_le_pow_left₀ (show 0 ≤ 49*n by omega) hh 2]
  have low : 386561*n^2 ≤ E n g := by
    rw [← hE]
    have := mul_le_mul hD hK (by positivity) (by omega)
    linarith only [this]
  by_contra! small
  have hn2 : 1024 ≤ n^2 := by nlinarith
  have high : 4800*g^3+547500*g ≤ 374000*n := by
    by_cases hq5 : 5*p ≤ q
    · obtain ⟨h8,h9⟩ := extreme p q n g hp hq5 rfl hg hl h4 small
      linarith only [h8,h9,h7]
    · have h8 : g ≤ 15 := by
        apply le_of_mul_le_mul_right _ (show 0 < p by omega)
        linarith only [h5,hq5]
      have h9 := pow_le_pow_left₀ hg.le h8 2
      linarith only [mul_le_mul_of_nonneg_right h9 hg.le,h6,h7]
  unfold E at low
  linarith only [low,hn2,mul_le_mul_of_nonneg_right high (show 0 ≤ n by omega),
    sq_nonneg g,show 0 ≤ g^4 by positivity]

end BalancedGaps

namespace BalancedGaps
open FifthMoments

def Input (w x y z : ℤ) : Prop := w^5+x^5+y^5+z^5=1 ∧ 1 < |w*x*y*z|

def Size (a b c d : ℤ) : Prop := 1 ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b < a

def Canonical (a b c d e s : ℤ) : Prop :=
  Size a b c d ∧ (e=1 ∨ e= -1) ∧ (s=1 ∨ s= -1) ∧ m a b c d e 5 = s

def Sorted (w x y z a b c d : ℤ) : Prop :=
  ∀ f : ℤ → ℤ, f |w|+f |x|+f |y|+f |z| = f a+f b+f c+f d

private theorem comparator (x y : ℤ) : ∃ a b : ℤ,
    |a| = max |x| |y| ∧ |b| = min |x| |y| ∧
    ∀ f : ℤ → ℤ, f a+f b=f x+f y := by
  rcases le_total |y| |x| with h|h
  · exact ⟨x,y,(max_eq_left h).symm,(min_eq_right h).symm,fun _ => rfl⟩
  · exact ⟨y,x,(max_eq_right h).symm,(min_eq_left h).symm,fun _ => add_comm _ _⟩

private theorem sorted_input (w x y z : ℤ) (h : Input w x y z) :
    ∃ a b c d : ℤ, 1 ≤ |d| ∧ |d| ≤ |c| ∧ |c| ≤ |b| ∧ |b| ≤ |a| ∧
      ∀ f : ℤ → ℤ, f a+f b+f c+f d = f w+f x+f y+f z := by
  obtain ⟨i,j,hi,hj,hij⟩ := comparator w x
  obtain ⟨k,l,hk,hl,hkl⟩ := comparator y z
  obtain ⟨a,u,ha,hu,hau⟩ := comparator i k
  obtain ⟨v,d,hv,hd,hvd⟩ := comparator j l
  obtain ⟨b,c,hb,hc,hbc⟩ := comparator u v
  have hn : w*x*y*z ≠ 0 := by
    have := h.2
    intro hh
    simp [hh] at this
  simp only [ne_eq, mul_eq_zero, not_or] at hn
  have hw : 1 ≤ |w| := by rw [abs_eq_max_neg]; omega
  have hx : 1 ≤ |x| := by rw [abs_eq_max_neg]; omega
  have hy : 1 ≤ |y| := by rw [abs_eq_max_neg]; omega
  have hz : 1 ≤ |z| := by rw [abs_eq_max_neg]; omega
  refine ⟨a,b,c,d,by omega,by omega,by omega,by omega,?_⟩
  intro f
  linarith only [hij f,hkl f,hau f,hvd f,hbc f]

private theorem fifth_jump {a b : ℤ} (hb : 1 ≤ b) (h : b < a) :
    b^5 + 31 ≤ a^5 := by
  have hp : 0 ≤ b-1 := by omega
  have hh : 0 ≤ (b-1)*(5*(b-1)^3+30*(b-1)^2+70*(b-1)+75) := by positivity
  have hle : (b+1)^5 ≤ a^5 := pow_le_pow_left₀ (by omega) (by omega) 5
  linarith only [hh,hle]

private theorem sign_bounds (z : ℤ) : -|z|^5 ≤ z^5 ∧ z^5 ≤ |z|^5 := by
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]
    have hh : 0 ≤ z^5 := by positivity
    omega
  · rw [abs_of_nonpos h]
    have hh : 0 ≤ (-z)^5 := pow_nonneg (neg_nonneg.mpr h) 5
    rw [show (-z)^5 = -(z^5) by ring] at hh ⊢
    omega

private theorem isolate {a b c d s : ℤ}
    (hd : 1 ≤ |d|) (hc : |d| ≤ |c|) (hb : |c| ≤ |b|) (ha : |b| ≤ a)
    (hs : s=1 ∨ s= -1) (h : a^5+b^5+c^5+d^5=s) :
    ∃ e, Canonical a |b| |c| |d| e s ∧ m a |b| |c| |d| e 1 = a+b+c+d := by
  have h1 : 1 ≤ |d|^5 := by simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) hd 5
  have h2 := pow_le_pow_left₀ (abs_nonneg d) hc 5
  have h3 := pow_le_pow_left₀ (abs_nonneg c) hb 5
  have h4 := pow_le_pow_left₀ (abs_nonneg b) ha 5
  obtain ⟨hcl,hcu⟩ := sign_bounds c
  obtain ⟨hdl,hdu⟩ := sign_bounds d
  have bneg : b < 0 := by
    by_contra! h0
    rw [show b^5 = |b|^5 by rw [abs_of_nonneg h0]] at h
    by_cases he : |d| < a
    · have := fifth_jump hd he
      omega
    · have eq : a = |d| := by omega
      have hm : |b|=a := by omega
      have hk : |c|=a := by omega
      have hc' : c^5=a^5 ∨ c^5= -a^5 := by
        rcases le_total 0 c with h'|h'
        · left; rw [← hk,abs_of_nonneg h']
        · right; rw [← hk,abs_of_nonpos h']; ring
      have hd' : d^5=a^5 ∨ d^5= -a^5 := by
        rcases le_total 0 d with h'|h'
        · left; rw [eq,abs_of_nonneg h']
        · right; rw [eq,abs_of_nonpos h']; ring
      rw [hm] at h
      omega
  have equation := h
  rw [show b^5= -|b|^5 by rw [abs_of_neg bneg]; ring] at equation
  have strict : |b| < a := by
    by_contra! hn
    rw [show |b|=a by omega] at equation
    have hc' : c^5=|c|^5 ∨ c^5= -|c|^5 := by
      rcases le_total 0 c with h'|h'
      · left; rw [abs_of_nonneg h']
      · right; rw [abs_of_nonpos h']; ring
    have hd' : d^5=|d|^5 ∨ d^5= -|d|^5 := by
      rcases le_total 0 d with h'|h'
      · left; rw [abs_of_nonneg h']
      · right; rw [abs_of_nonpos h']; ring
    rcases hc.eq_or_lt with e|e
    · rw [← e] at hc'
      omega
    · have := fifth_jump hd e
      omega
  have cneg : c < 0 := by
    by_contra! h0
    rw [show c^5 = |c|^5 by rw [abs_of_nonneg h0]] at equation
    have := fifth_jump (by omega : 1 ≤ |b|) strict
    omega
  have sz : Size a |b| |c| |d| := ⟨hd,hc,hb,strict⟩
  rcases le_total 0 d with h0|h0
  · refine ⟨1,⟨sz,Or.inl rfl,hs,?_⟩,?_⟩ <;> unfold m <;>
      rw [abs_of_neg bneg, abs_of_neg cneg, abs_of_nonneg h0] <;> linarith only [h]
  · refine ⟨-1,⟨sz,Or.inr rfl,hs,?_⟩,?_⟩ <;> unfold m <;>
      rw [abs_of_neg bneg, abs_of_neg cneg, abs_of_nonpos h0] <;> linarith only [h]

theorem normalize (w x y z : ℤ) (h : Input w x y z) :
    ∃ a b c d e s : ℤ, Sorted w x y z a b c d ∧ Canonical a b c d e s ∧
      m a b c d e 1 = s*(w+x+y+z) := by
  obtain ⟨a,b,c,d,hd,hc,hb,ha,hf⟩ := sorted_input w x y z h
  have he : a^5+b^5+c^5+d^5=1 := (hf (fun t => t^5)).trans h.1
  have hl : a+b+c+d=w+x+y+z := hf (fun t => t)
  have ho : Sorted w x y z |a| |b| |c| |d| := fun f => (hf (fun t => f |t|)).symm
  rcases le_total 0 a with h0|h0
  · rw [abs_of_nonneg h0] at ha ho
    obtain ⟨e,he',hl'⟩ := isolate hd hc hb ha (Or.inl rfl) he
    exact ⟨a,|b|,|c|,|d|,e,1,ho,he',by linarith only [hl',hl]⟩
  · rw [abs_of_nonpos h0] at ha ho
    have hneg : (-a)^5+(-b)^5+(-c)^5+(-d)^5= -1 := by linear_combination -he
    obtain ⟨e,he',hl'⟩ := isolate (a:= -a) (b:= -b) (c:= -c) (d:= -d)
      (by simpa using hd) (by simpa using hc) (by simpa using hb) (by simpa using ha) (Or.inr rfl) hneg
    simp only [abs_neg] at he' hl'
    exact ⟨-a,|b|,|c|,|d|,e,-1,ho,he',by linarith only [hl',hl]⟩

end BalancedGaps

namespace BalancedGaps
open FifthMoments

private theorem triangle {a b c d e s : ℤ} (hw : Canonical a b c d e s) : a < b+c := by
  obtain ⟨⟨hd,hcd,hbc,hab⟩,he,hs,hw⟩ := hw
  by_contra! hle
  have hc : 1 ≤ c := by omega
  have hb : 1 ≤ b := by omega
  have hc5 : 1 ≤ c^5 := by simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1) hc 5
  have hd5 := pow_le_pow_left₀ (show 0 ≤ d by omega) hcd 5
  have ha5 := pow_le_pow_left₀ (show 0 ≤ b+c by omega) hle 5
  have h1 := mul_le_mul_of_nonneg_right hbc (show 0 ≤ c^4 by positivity)
  have h2 : 0 ≤ 5*b^4*c+10*b^3*c^2+10*b^2*c^3 := by positivity
  have h3 : 0 ≤ d^5 := by positivity
  unfold m at hw
  rcases he with rfl|rfl <;> rcases hs with rfl|rfl <;>
    linarith only [hw,hc5,hd5,ha5,h1,h2,h3]

theorem gap_of_balance {a b c d e s : ℤ} (hw : Canonical a b c d e s)
    (hl : m a b c d e 1 = s) :
    e=1 ∧ s= -1 ∧ a+d+1=b+c ∧ 10*(2*(a-b)+1)^2 < 2*(a-c)+1 := by
  have ht := triangle hw
  obtain ⟨⟨hd,hcd,hbc,hab⟩,he,hs,hw⟩ := hw
  have hm := (lower_moments hab hbc hcd hd he (hw.le.trans (by omega))).1
  have hs' : s= -1 := by omega
  have he' : e=1 := by
    rcases he with h|h
    · exact h
    · rw [h] at hl
      unfold m at hl
      norm_num at hl
      omega
  subst e s
  unfold m at hw hl
  norm_num at hw hl
  have hlin : a+d+1=b+c := by omega
  have hq := transform a b c d hlin (by omega)
  exact ⟨rfl,rfl,hlin,quadratic_gap _ _ _ (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hq⟩

private theorem fifth_mod30 (x : ℤ) : x^5 % 30 = x % 30 := by
  have he : x^5 % 30 = (x%30)^5 % 30 :=
    Int.ModEq.pow 5 (show x ≡ x % 30 [ZMOD 30] from (Int.emod_emod x 30).symm)
  rw [he]
  have lo := Int.emod_nonneg x (by decide : (30 : ℤ) ≠ 0)
  have hi := Int.emod_lt_of_pos x (by decide : (0 : ℤ) < 30)
  interval_cases x % 30 <;> norm_num

/-- A necessary disjunction for EVERY nontrivial solution of the original equation.
The variables a,b,c,d are its absolute values in descending order. -/
theorem original_constraint (w x y z : ℤ) (h : Input w x y z) :
    ∃ a b c d e s : ℤ, Sorted w x y z a b c d ∧ Canonical a b c d e s ∧
      m a b c d e 1 = s*(w+x+y+z) ∧
      (29 ≤ |w+x+y+z| ∨
       (w+x+y+z=1 ∧ e=1 ∧ s= -1 ∧ a+d+1=b+c ∧
        10*(2*(a-b)+1)^2 < 2*(a-c)+1)) := by
  obtain ⟨a,b,c,d,e,s,hs,hc,hl⟩ := normalize w x y z h
  refine ⟨a,b,c,d,e,s,hs,hc,hl,?_⟩
  by_cases hw : 29 ≤ |w+x+y+z|
  · exact Or.inl hw
  · have e1 := h.1
    have e2 := fifth_mod30 w
    have e3 := fifth_mod30 x
    have e4 := fifth_mod30 y
    have e5 := fifth_mod30 z
    rw [abs_eq_max_neg] at hw
    have he : w+x+y+z=1 := by omega
    rw [he,mul_one] at hl
    exact Or.inr ⟨he,gap_of_balance hc hl⟩

/-- Uniform motion with a fixed sign pattern cannot yield a second solution,
even if we allow the sign of the target to flip. -/
theorem same_gaps_unique {a b c d a' b' c' d' e s s' : ℤ}
    (h : Canonical a b c d e s) (h' : Canonical a' b' c' d' e s')
    (h1 : a-b=a'-b') (h2 : b-c=b'-c') (h3 : c-d=c'-d') : d=d' := by
  obtain ⟨⟨hd,hcd,hbc,hab⟩,he,hs,hw⟩ := h
  obtain ⟨⟨hd',hcd',hbc',hab'⟩,_,hs',hw'⟩ := h'
  rcases lt_trichotomy d d' with hlt|heq|hgt
  · have hn := no_second_hit hab hbc hcd hd he (hw.le.trans (by omega)) (d'-d) (by omega)
    rw [show a+(d'-d)=a' by omega,show b+(d'-d)=b' by omega,
      show c+(d'-d)=c' by omega,show d+(d'-d)=d' by omega] at hn
    omega
  · exact heq
  · have hn := no_second_hit hab' hbc' hcd' hd' he (hw'.le.trans (by omega)) (d-d') (by omega)
    rw [show a'+(d-d')=a by omega,show b'+(d-d')=b by omega,
      show c'+(d-d')=c by omega,show d'+(d-d')=d by omega] at hn
    omega

end BalancedGaps

namespace AllGaps
open BalancedGaps FifthMoments

def L (t p q n : ℤ) : ℤ :=
  let S := p^2+q^2
  let g := 4*p*q-t*n
  4*g*n^3 + 4*S*g*n + 10*t^2*g*n + 3*t^3*n^2 -
    t*g^2 - 4*t*S^2 - 20*t*S*n^2 - 8*t^3*S

def residue (t p q n : ℤ) : ℤ :=
  let g := 4*p*q-t*n
  500*t^2*(p^2+q^2) - 100*t*g*n - 16*g^2 - 75*t^4

def factor (t g n S : ℤ) := (50*t*n-4*g)^2 + 500*t^2*S + 1075*t^4

def cost (t g n s : ℤ) :=
  4800*g^3*t*n - 256*g^4 + 547500*g*t^5*n - 80900*g^2*t^4 - 130625*t^8 - 12800000*s*t^3

set_option maxHeartbeats 1000000 in
theorem algebra (t p q n g S s : ℤ) (eg : g=4*p*q-t*n) (es : S=p^2+q^2)
    (he : 5*L t p q n = 4*t^5+1024*s) :
    residue t p q n * factor t g n S = cost t g n s := by
  subst g S
  unfold residue factor cost
  unfold L at he
  dsimp only at he ⊢
  linear_combination -12500*t^3 * he

set_option maxHeartbeats 1000000 in
theorem from_powers (a b c d t s : ℤ) (ht : t=b+c-a-d)
    (he : a^5+d^5-b^5-c^5=s) :
    5*L t (2*(a-b)+t) (2*(a-c)+t) (2*(b+c)-t) = 4*t^5+1024*s := by
  subst t
  unfold L
  dsimp only
  linear_combination 1024 * he

set_option maxHeartbeats 800000 in
theorem g_bounds (t p q n g S s : ℤ) (ht : 1 ≤ t) (hp : 30*t^2 ≤ p) (hq : p ≤ q)
    (hn : q ≤ n) (hs : s=1 ∨ s= -1) (eg : g=4*p*q-t*n) (es : S=p^2+q^2)
    (he : 5*L t p q n = 4*t^5+1024*s) : 0 < g ∧ g*n < 5*t*S := by
  have tp : t ≤ t^2 := by nlinarith
  have pt : 30 ≤ p := by omega
  have npos : 30 ≤ n := by omega
  have s0 : 1800 ≤ S := by nlinarith [sq_nonneg (q-30),sq_nonneg (p-30)]
  have st : t^2 ≤ S := by nlinarith [sq_nonneg q]
  have st' : t^2 ≤ n^2 := by nlinarith
  have e : 5*(4*g*n^3 + 4*S*g*n + 10*t^2*g*n + 3*t^3*n^2 -
             t*g^2 - 4*t*S^2 - 20*t*S*n^2 - 8*t^3*S) = 4*t^5 + 1024*s := by
    rw [eg,es]
    exact he
  have enough : 1024 ≤ t*S*n^2 := by
    have hh : 1 ≤ n^2 := by nlinarith
    have hh' := mul_le_mul ht s0 (by decide) (by omega)
    linarith only [mul_le_mul hh' hh (by decide) (by positivity : 0 ≤ t*S)]
  have hg : 0 < g := by
    by_contra! ng
    have h1 := mul_nonpos_of_nonpos_of_nonneg ng (show 0 ≤ n^3 by positivity)
    have h2 := mul_nonpos_of_nonpos_of_nonneg ng (show 0 ≤ S*n by positivity)
    have h3 := mul_nonpos_of_nonpos_of_nonneg ng (show 0 ≤ t^2*n by positivity)
    have h4 := mul_le_mul_of_nonneg_right st (show 0 ≤ t*n^2 by positivity)
    have h5 : 0 ≤ t*g^2+4*t*S^2+8*t^3*S := by positivity
    have h6 : 0 ≤ t^5 := by positivity
    linarith only [e,enough,h1,h2,h3,h4,h5,h6,show -1 ≤ s by omega]
  refine ⟨hg,?_⟩
  by_contra! hl
  have hgS : g ≤ 2*S := by nlinarith [sq_nonneg (p-q),show 0 ≤ t*n by positivity]
  have h1 := mul_le_mul_of_nonneg_right hl (sq_nonneg n)
  have h2 := mul_le_mul_of_nonneg_right hl (show 0 ≤ S by omega)
  have h3 := mul_le_mul_of_nonneg_right hl (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hgS 2) (show 0 ≤ t by omega)
  have h5 := mul_le_mul_of_nonneg_right st (show 0 ≤ t^3 by positivity)
  have h6 : 1024 ≤ t*S^2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ (1800:ℤ) by decide) s0 2
    linarith only [mul_le_mul ht hh (by decide) (by omega)]
  linarith only [e,h1,h2,h3,h4,h5,h6,show s ≤ 1 by omega,
    show 0 ≤ t^3*S by positivity, show 0 ≤ t^3*n^2 by positivity]

end AllGaps

namespace AllGaps
open BalancedGaps FifthMoments

private theorem size_bounds (t p q n g : ℤ) (ht : 1 ≤ t) (hp : 30*t^3 ≤ p)
    (hq : p ≤ q) (hn : q ≤ n) (eg : g=4*p*q-t*n) (hg : 0 < g)
    (hl : g*n < 5*t*(p^2+q^2)) :
    7*p*q ≤ 2*t*n ∧ g*p ≤ 3*t^2*q ∧ 1000*g*t^3 ≤ n ∧ 3150*t^5 ≤ n := by
  have t3 : t ≤ t^3 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ (3:ℕ))
  have pp : 30 ≤ p := by omega
  have qp : 0 < q := by omega
  have pq := pow_le_pow_left₀ (show 0 ≤ p by omega) hq 2
  have hpq := mul_le_mul_of_nonneg_left pq (show 0 ≤ t by omega)
  have hb : g < 10*t*q := by
    apply lt_of_mul_lt_mul_right _ qp.le
    linarith only [hl,hpq,mul_le_mul_of_nonneg_left hn hg.le]
  have h1 : 7*p*q ≤ 2*t*n := by
    linarith only [eg,hb,mul_le_mul_of_nonneg_right (show 30*t ≤ p by omega) qp.le,
      show 0 ≤ t*q by positivity]
  have h2 : g*p ≤ 3*t^2*q := by
    apply le_of_mul_le_mul_right _ qp
    linarith only [mul_le_mul_of_nonneg_right h1 hg.le,
      mul_lt_mul_of_pos_left hl (show 0 < t by omega),
      mul_le_mul_of_nonneg_left pq (sq_nonneg t),show 0 ≤ t^2*q^2 by positivity]
  have hpp := pow_le_pow_left₀ (show 0 ≤ 30*t^3 by positivity) hp 2
  have h3 : 1000*g*t^3 ≤ n := by
    apply le_of_mul_le_mul_right _ (show 0 < t^3 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hpp hg.le,
      mul_le_mul_of_nonneg_right h2 (show 0 ≤ p by omega),
      mul_le_mul_of_nonneg_right h1 (sq_nonneg t),show 0 ≤ g*t^6 by positivity]
  have h4 : 3150*t^5 ≤ n := by
    apply le_of_mul_le_mul_right _ (show 0 < t by omega)
    linarith only [hpp,h1,mul_le_mul_of_nonneg_left hq (show 0 ≤ p by omega)]
  exact ⟨h1,h2,h3,h4⟩

private theorem cube (t p q n g : ℤ) (ht : 1 ≤ t) (hp : 30*t^3 ≤ p)
    (hq : p ≤ q) (hg : 0 < g) (hl : g*n < 5*t*(p^2+q^2))
    (h1 : 7*p*q ≤ 2*t*n) (h2 : g*p ≤ 3*t^2*q) (h3 : 1000*g*t^3 ≤ n)
    (small : 2*t^3*q ≤ p^2) : 3*g^3 ≤ t*n := by
  have pp : 0 < p := lt_of_lt_of_le (by positivity) hp
  have qp : 0 < q := by omega
  by_cases large : 5*p ≤ q
  · have hr := pow_le_pow_left₀ (show 0 ≤ 5*p by positivity) large 2
    have hgp : 2*g*p ≤ 3*t^2*q := by
      apply le_of_mul_le_mul_right _ qp
      linarith only [mul_le_mul_of_nonneg_right h1 hg.le,
        mul_lt_mul_of_pos_left hl (show 0 < t by omega),
        mul_le_mul_of_nonneg_left hr (sq_nonneg t),show 0 ≤ t^2*q^2 by positivity]
    have hcube := pow_le_pow_left₀ (show 0 ≤ 2*g*p by positivity) hgp 3
    have hsq := pow_le_pow_left₀ (show 0 ≤ 2*t^3*q by positivity) small 2
    apply le_of_mul_le_mul_right _ (show 0 < p^3 by positivity)
    linarith only [hcube,mul_le_mul_of_nonneg_right hsq qp.le,
      mul_le_mul_of_nonneg_right h1 (show 0 ≤ p^3 by positivity),show 0 ≤ p^4*q by positivity]
  · have hgp : g ≤ 15*t^2 := by
      apply le_of_mul_le_mul_right _ pp
      linarith only [h2,mul_le_mul_of_nonneg_left (le_of_not_ge large) (sq_nonneg t)]
    have hh := pow_le_pow_left₀ hg.le hgp 2
    linarith only [mul_le_mul_of_nonneg_right hh hg.le,
      mul_le_mul_of_nonneg_left h3 (show 0 ≤ t by omega),show 0 ≤ g*t^4 by positivity]

private theorem squeeze (t n g S s : ℤ) (ht : 1 ≤ t) (hg : 0 < g)
    (hs : s=1 ∨ s= -1) (hS : 0 ≤ S) (h3 : 1000*g*t^3 ≤ n) (h4 : 3150*t^5 ≤ n)
    (hc : 3*g^3 ≤ t*n) : 0 < cost t g n s ∧ cost t g n s < factor t g n S := by
  have htp : 1 ≤ t^3 := one_le_pow₀ ht
  have ht5 : t^3 ≤ t^5 := pow_le_pow_right₀ ht (by decide)
  have hn : 0 < n := by omega
  have tg : 1000*g ≤ t*n := by
    have hh := mul_le_mul_of_nonneg_left htp hg.le
    nlinarith only [h3,hh,mul_le_mul_of_nonneg_right ht hn.le]
  have l1 : 0 ≤ g^3*(4800*t*n-256*g) := mul_nonneg (by positivity) (by linarith only [tg,hg])
  have l2 : 0 ≤ g*t^4*(547500*t*n-80900*g-400000*t*n) :=
    mul_nonneg (by positivity) (by linarith only [tg,hg])
  have lc : 100*t^8 ≤ g*t^5*n := by
    linarith only [mul_le_mul_of_nonneg_left (show 100*t^3 ≤ n by omega)
      (show 0 ≤ t^5 by positivity),mul_le_mul_of_nonneg_right (show 1 ≤ g by omega)
      (show 0 ≤ t^5*n by positivity)]
  have t8 : t^3 ≤ t^8 := pow_le_pow_right₀ ht (by decide)
  have hbase : 0 < t^3 := by positivity
  have lo : 0 < cost t g n s := by
    unfold cost
    rcases hs with rfl|rfl <;> linarith only [l1,l2,lc,t8,hbase]
  have highK : 2401*t^2*n^2 ≤ factor t g n S := by
    have hx : 49*t*n ≤ 50*t*n-4*g := by linarith only [tg,hg]
    unfold factor
    linarith only [pow_le_pow_left₀ (show 0 ≤ 49*t*n by positivity) hx 2,
      show 0 ≤ t^2*S by positivity,show 0 ≤ t^4 by positivity]
  have hot : 3150 ≤ n := by omega
  have hh : 3150*t ≤ n := by
    have := pow_le_pow_right₀ ht (by decide : 1 ≤ (5:ℕ))
    simp only [pow_one] at this
    omega
  have hv : 9900000*t^3 ≤ t^2*n^2 := by
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hot hh (by positivity) hn.le)
      (sq_nonneg t),hbase]
  refine ⟨lo,?_⟩
  unfold cost
  have hu := mul_le_mul_of_nonneg_right hc (show 0 ≤ t*n by positivity)
  have hw := mul_le_mul_of_nonneg_right h3 (show 0 ≤ t^2*n by positivity)
  rcases hs with rfl|rfl <;> linarith only [highK,hv,hbase,hu,hw,
    show 0 ≤ g^4 by positivity,show 0 ≤ g^2*t^4 by positivity,
    show 0 ≤ t^8 by positivity]

theorem universal_gap (t p q n s : ℤ) (ht : 1 ≤ t)
    (hq : p ≤ q) (hn : q ≤ n) (hs : s=1 ∨ s= -1)
    (he : 5*L t p q n = 4*t^5+1024*s) :
    p < 30*t^3 ∨ p^2 < 2*t^3*q := by
  by_contra! bad
  obtain ⟨hp,small⟩ := bad
  let g := 4*p*q-t*n
  let S := p^2+q^2
  have hpp : 30*t^2 ≤ p := by
    linarith only [hp,pow_le_pow_right₀ ht (by decide : 2 ≤ (3:ℕ))]
  obtain ⟨hg,hl⟩ := g_bounds t p q n g S s ht hpp hq hn hs rfl rfl he
  obtain ⟨h1,h2,h3,h4⟩ := size_bounds t p q n g ht hp hq hn rfl hg hl
  have hc := cube t p q n g ht hp hq hg hl h1 h2 h3 small
  obtain ⟨lo,hi⟩ := squeeze t n g S s ht hg hs (by unfold S; positivity) h3 h4 hc
  have e := algebra t p q n g S s rfl rfl he
  have hk := lo.trans hi
  have hd : 0 < residue t p q n := pos_of_mul_pos_left (e.symm ▸ lo : 0 < residue t p q n * factor t g n S) hk.le
  have := mul_le_mul_of_nonneg_right (show 1 ≤ residue t p q n by omega) hk.le
  linarith only [e,hi,this]

/-- With A>B≥C≥D the descending absolute values and T the absolute
value of the signed sum, the new constraint controls two scaled gaps. -/
def Restricted (a b c t : ℤ) : Prop :=
  let p := 2*(a-b)+t
  let q := 2*(a-c)+t
  p < 30*t^3 ∨ p^2 < 2*t^3*q

theorem all_inputs (w x y z : ℤ) (h : Input w x y z) :
    ∃ a b c d e s : ℤ, Sorted w x y z a b c d ∧ Canonical a b c d e s ∧
      m a b c d e 1 = s*(w+x+y+z) ∧ Restricted a b c |w+x+y+z| ∧
      (29 ≤ |w+x+y+z| ∨
       (w+x+y+z=1 ∧ e=1 ∧ s= -1 ∧ a+d+1=b+c ∧
        10*(2*(a-b)+1)^2 < 2*(a-c)+1)) := by
  obtain ⟨a,b,c,d,e,s,hsort,hw,hl,hspecial⟩ := original_constraint w x y z h
  refine ⟨a,b,c,d,e,s,hsort,hw,hl,?_,hspecial⟩
  let t := |w+x+y+z|
  obtain ⟨⟨hd,hcd,hbc,hab⟩,he,hs,hw⟩ := hw
  have hm := (lower_moments hab hbc hcd hd he (hw.le.trans (by omega))).1
  have ht : t=b+c-a-e*d := by
    unfold t
    unfold m at hl hm
    rw [abs_eq_max_neg]
    rcases hs with rfl|rfl <;> norm_num at hl hm <;> omega
  have ht1 : 1 ≤ t := by
    unfold m at hm
    norm_num at hm
    omega
  have eq : a^5+(e*d)^5-b^5-c^5=s := by
    unfold m at hw
    rcases he with rfl|rfl <;> linear_combination hw
  have hx := from_powers a b c (e*d) t s ht eq
  have hcn : 2*(a-c)+t ≤ 2*(b+c)-t := by
    rcases he with rfl|rfl <;> norm_num at ht <;> omega
  exact universal_gap t _ _ _ s ht1 (by omega) hcn hs hx

end AllGaps

namespace AppliedGaps
open BalancedGaps FifthMoments AllGaps Reverse515053 FifthPowers

/-- The residue ordering is kept separate from sorting by absolute value. -/
def Pass (w x y z : ℤ) : Prop :=
  ∃ a b c d : ℤ, Sorted w x y z a b c d ∧ Size a b c d ∧
      Restricted a b c |w+x+y+z| ∧
      (29 ≤ |w+x+y+z| ∨
       (w+x+y+z=1 ∧ a+d+1=b+c ∧ 10*(2*(a-b)+1)^2 < 2*(a-c)+1))

theorem passNecessary (w x y z : ℤ) (h : Input w x y z) : Pass w x y z := by
  obtain ⟨a,b,c,d,e,s,h1,h2,_,h3,h4⟩ := all_inputs w x y z h
  refine ⟨a,b,c,d,h1,h2.1,h3,?_⟩
  rcases h4 with h4|⟨h4,_,_,h5,h6⟩
  · exact Or.inl h4
  · exact Or.inr ⟨h4,h5,h6⟩

def Remaining (L : List ℤ) := ¬ region (fun a b x y => Eligible a b x y ∧ Pass a b x y) L

theorem trim (L : List ℤ) : Exclude L ↔ Remaining L := by
  unfold Exclude Remaining
  apply not_congr
  constructor
  · rintro ⟨w,x,y,z,hel,he,hrest⟩
    exact ⟨w,x,y,z,⟨hel,passNecessary _ _ _ _ ⟨he,hel.1⟩⟩,he,hrest⟩
  · rintro ⟨w,x,y,z,⟨hel,_⟩,he,hrest⟩
    exact ⟨w,x,y,z,hel,he,hrest⟩

theorem four_remaining : (¬ Goal515053) ↔
    Remaining [1,12] ∧ Remaining [0,2,5,11] ∧ Remaining [6,7,21,20] ∧
    Remaining [26,27,25,30] := by
  rw [fourExclusions]
  simp only [excludeA,excludeB,excludeC,excludeD,trim]

/-- A family excluded at unbounded sizes by the general inequality. -/
theorem no_ray (M k t N : ℤ) (ht : 1 ≤ t) (hM : 100*t^3 ≤ M)
    (hk : 0 < k) (hk' : k ≤ 31) (hN : 0 ≤ N) :
    (N+3*M)^5+(k-4*M-N)^5+(N+2*M+t)^5+(-(N+M+k))^5 ≠ 1 := by
  intro he
  let a := N+4*M-k
  let b := N+3*M
  let c := N+2*M+t
  let d := N+M+k
  have hb : t ≤ t^3 := by simpa using pow_le_pow_right₀ ht (by decide : 1 ≤ (3:ℕ))
  have h0 : 100 ≤ M := by omega
  have ha : t=b+c-a-d := by unfold a b c d; omega
  have he' : a^5+d^5-b^5-c^5= -1 := by unfold a b c d; linear_combination -he
  have h := from_powers a b c d t (-1) ha he'
  have hq : 2*(a-b)+t ≤ 2*(a-c)+t := by unfold a b c; omega
  have hn : 2*(a-c)+t ≤ 2*(b+c)-t := by unfold a b c; omega
  have hp : M ≤ 2*(a-b)+t := by unfold a b; omega
  have hq' : 2*(a-c)+t ≤ 4*M := by unfold a c; omega
  rcases universal_gap _ _ _ _ _ ht hq hn (Or.inr rfl) h with lo|hi
  · omega
  · have h1 := pow_le_pow_left₀ (show 0 ≤ M by omega) hp 2
    have h2 := mul_le_mul_of_nonneg_left hq' (show 0 ≤ 2*t^3 by positivity)
    have h3 := mul_le_mul_of_nonneg_right hM (show 0 ≤ M by omega)
    linarith only [hi,h1,h2,h3,show 0 ≤ t^3*M by positivity]

/-- These rejected families genuinely meet the old ordering and congruence
conditions, even with a prescribed additional modulus and arbitrarily large bases. -/
def RayIn (m H : ℤ) (L : List ℤ) : Prop :=
  ∃ a b x y : ℤ, Eligible a b x y ∧ H < a ∧ H < -b ∧ H < x ∧ H < -y ∧
    (1-a^5-b^5)%31 ∈ L ∧ (1-a^5-b^5)%41 ∈ sums41 ∧
    (1-a^5-b^5)%61 ∈ sums61 ∧
    a^5+b^5+x^5+y^5 ≡ 1 [ZMOD m] ∧ a^5+b^5+x^5+y^5 ≠ 1

private theorem rem (M k p : ℤ) (hpd : p ∣ M) :
    (1-(3*M)^5-(k-4*M)^5)%p = (1-k^5)%p := by
  have hm0 := Int.modEq_zero_iff_dvd.mpr hpd
  have hb := (Int.ModEq.refl k).sub (hm0.mul_left 4)
  have hu := ((Int.ModEq.refl 1).sub ((hm0.mul_left 3).pow 5)).sub (hb.pow 5)
  rw [show (1-(3*(0:ℤ))^5-(k-4*0)^5) = 1-k^5 by ring] at hu
  exact hu

private theorem direct (M m k : ℤ) (h : M ≡ 0 [ZMOD m]) :
    (3*M)^5+(k-4*M)^5+(2*M+1)^5+(-(M+k))^5 ≡ 1 [ZMOD m] := by
  have hb := (Int.ModEq.refl k).sub (h.mul_left 4)
  have hx := (h.mul_left 2).add_right 1
  have hy := (h.add_right k).neg
  have hh := ((((h.mul_left 3).pow 5).add (hb.pow 5)).add (hx.pow 5)).add (hy.pow 5)
  rw [show (3*(0:ℤ))^5 + (k-4*0)^5 + (2*0+1)^5 + (-(0+k))^5 = 1 by ring] at hh
  exact hh

private theorem orderTest (M k : ℤ) (h5 : 5 ∣ 3*M) (h11 : 11 ∣ 3*M)
    (hk : 0 < k) (hk' : k ≤ 31) (hM : 100 ≤ M) :
    Eligible (3*M) (k-4*M) (2*M+1) (-(M+k)) := by
  refine ⟨?_,h5,dvd_mul_of_dvd_left h11 _, Or.inl ?_⟩
  · have nz : 3*M*(k-4*M)*(2*M+1)*(-(M+k)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)) (by omega)
    have hd := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h5
      (k-4*M)) (2*M+1)) (-(M+k))
    rw [abs_eq_max_neg]
    omega
  · simp only [abs_eq_max_neg]
    constructor <;> omega

private theorem never (M k : ℤ) (hk : 0 < k) (hk' : k ≤ 31) (hM : 100 ≤ M) :
    (3*M)^5+(k-4*M)^5+(2*M+1)^5+(-(M+k))^5 ≠ 1 := by
  have ht := no_ray M k 1 0 (by decide) (by norm_num; omega) hk hk' (by decide)
  rw [zero_add,sub_zero,zero_add,zero_add] at ht
  exact ht

private theorem base (m H k M : ℤ) (hH : 0 ≤ H) (hk : 0 < k) (hk' : k ≤ 31)
    (L : List ℤ) (hl : (1-k^5)%31 ∈ L) (hM : H+100 ≤ M)
    (h5 : 5 ∣ 3*M) (h11 : 11 ∣ 3*M) (h31 : 31 ∣ M) (h41 : 41 ∣ M)
    (h61 : 61 ∣ M) (h : M ≡ 0 [ZMOD m]) : RayIn m H L := by
  have hm : 100 ≤ M := by linarith only [hM,hH]
  have ha : H < 3*M := by linarith only [hM,hH]
  have hb : H < -(k-4*M) := by linarith only [hM,hH,hk']
  have hx : H < 2*M+1 := by linarith only [hM,hH]
  have hy : H < -(-(M+k)) := by linarith only [hM,hH,hk]
  refine ⟨3*M,k-4*M,2*M+1,-(M+k),orderTest M k h5 h11 hk hk' hm,
    ha,hb,hx,hy,?_,?_,?_,direct M m k h,never M k hk hk' hm⟩
  · rw [rem M k 31 h31]
    exact hl
  · rw [rem M k 41 h41,show 1-k^5=(1:ℤ)^5+(-k)^5 by ring]
    exact pair41 1 (-k)
  · rw [rem M k 61 h61,show 1-k^5=(1:ℤ)^5+(-k)^5 by ring]
    exact pair61 1 (-k)

private theorem in_lane (m H k : ℤ) (hm : 0 < m) (hH : 0 ≤ H)
    (hk : 0 < k) (hk' : k ≤ 31) (L : List ℤ) (hl : (1-k^5)%31 ∈ L) :
    RayIn m H L := by
  let B := m*(H+1)
  have hB : H+1 ≤ B := by
    unfold B
    nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) hH]
  apply base m H k (4264205*B) hH hk hk' L hl
  · omega
  · exact ⟨2558523*B, by ring⟩
  · exact ⟨1162965*B, by ring⟩
  · exact ⟨137555*B, by ring⟩
  · exact ⟨104005*B, by ring⟩
  · exact ⟨69905*B, by ring⟩
  · exact Int.modEq_zero_iff_dvd.mpr ⟨4264205*(H+1),by unfold B;ring⟩

theorem all_four_unbounded (m H : ℤ) (hm : 0 < m) (hH : 0 ≤ H) :
    RayIn m H [1,12] ∧ RayIn m H [0,2,5,11] ∧
    RayIn m H [6,7,21,20] ∧ RayIn m H [26,27,25,30] :=
  ⟨in_lane m H 31 hm hH (by decide) (by decide) _ (by decide),
   in_lane m H 2 hm hH (by decide) (by decide) _ (by decide),
   in_lane m H 3 hm hH (by decide) (by decide) _ (by decide),
   in_lane m H 11 hm hH (by decide) (by decide) _ (by decide)⟩

end AppliedGaps

#print axioms Reverse515053.fourExclusions
#print axioms FifthMoments.lower_moments
#print axioms BalancedGaps.same_gaps_unique
#print axioms BalancedGaps.quadratic_gap
#print axioms BalancedGaps.original_constraint
#print axioms AllGaps.universal_gap
#print axioms AllGaps.all_inputs
#print axioms AppliedGaps.four_remaining
#print axioms AppliedGaps.no_ray
#print axioms AppliedGaps.all_four_unbounded
