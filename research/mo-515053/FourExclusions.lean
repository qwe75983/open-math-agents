import Mathlib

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

#print axioms Reverse515053.crossed
#print axioms Reverse515053.fourExclusions
#print axioms Reverse515053.allLanesSurvive
