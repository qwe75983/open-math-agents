import OMAStatements.S_oeis_a056606
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic

namespace OMA.P_oeis_a056606

open OMA.S_oeis_a056606

private lemma lcm_choose_pos (n : ℕ) :
    0 < (Finset.range (n + 1)).lcm (fun k => Nat.choose n k) := by
  rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  exact fun k hk => (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).ne'

private lemma prime_dvd_finset_lcm {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ s.lcm f) : ∃ x ∈ s, p ∣ f x :=
  (hp.prime.dvd_finsetProd_iff f).mp (hd.trans (Finset.lcm_dvd fun _ hb => Finset.dvd_prod_of_mem f hb))

private lemma two_dvd_lcm_of_not_pow_two {n : ℕ} (hnot : ∀ m : ℕ, n + 1 ≠ 2 ^ m) :
    2 ∣ (Finset.range (n + 1)).lcm (fun k => Nat.choose n k) := by
  let r := Nat.factorization (n + 1) 2
  obtain ⟨q, hq⟩ := Nat.ordProj_dvd (n + 1) 2
  have hq_odd : ¬ 2 ∣ q := by
    rintro ⟨c, rfl⟩
    have hle : r + 1 ≤ (n + 1).factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp
        ⟨c, by rw [hq, pow_succ]; ring⟩
    omega
  have hq_ge3 : 3 ≤ q := by
    rcases q with _ | _ | _ | q
    · omega
    · exact absurd (by simpa using hq) (hnot r)
    · exact absurd (dvd_refl 2) hq_odd
    · omega
  have hk_le : 2 ^ r ≤ n := by
    have : 3 * 2 ^ r ≤ n + 1 := by nlinarith
    omega
  have hk_pos : 0 < 2 ^ r := Nat.pow_pos (by norm_num)
  have hrec : Nat.choose n (2 ^ r) * 2 ^ r = Nat.choose n (2 ^ r - 1) * (n + 1 - 2 ^ r) := by
    simpa [show 2 ^ r - 1 + 1 = 2 ^ r by omega, show n - (2 ^ r - 1) = n + 1 - 2 ^ r by omega]
      using Nat.choose_succ_right_eq n (2 ^ r - 1)
  have hceq : Nat.choose n (2 ^ r) = Nat.choose n (2 ^ r - 1) * (q - 1) := by
    refine Nat.eq_of_mul_eq_mul_right hk_pos ?_
    rw [hrec, show n + 1 - 2 ^ r = 2 ^ r * (q - 1) by rw [hq, Nat.mul_sub_left_distrib, mul_one]]
    ring
  have h2_q1 : 2 ∣ q - 1 := by omega
  have h2_ch : 2 ∣ Nat.choose n (2 ^ r) := by
    rw [hceq]
    exact dvd_mul_of_dvd_right h2_q1 _
  exact dvd_trans h2_ch (Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le)))

private lemma odd_prime_dvd_lcm {n m p : ℕ} (hn : n + 1 = 2 ^ m) (hp : p.Prime)
    (hp2 : 2 < p) (hpn : p ≤ n) :
    p ∣ (Finset.range (n + 1)).lcm (fun k => Nat.choose n k) := by
  have hp_ndvd : ¬ p ∣ n + 1 := by
    rintro hd
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow (hn ▸ hd))
    omega
  have hmod_lt : n % p < p - 1 := by
    have hlt : n % p < p := Nat.mod_lt n hp.pos
    by_contra hge
    have heq : n % p = p - 1 := by omega
    have hdiv : p ∣ n + 1 := by
      refine ⟨n / p + 1, ?_⟩
      have hdm := Nat.div_add_mod n p
      have hmul : p * (n / p + 1) = p * (n / p) + p := by ring
      omega
    exact hp_ndvd hdiv
  let k := n % p + 1
  have hk_pos : 1 ≤ k := by omega
  have hk_lt_p : k < p := by omega
  have hk_le_n : k ≤ n := by omega
  have hrec : Nat.choose n k * k = Nat.choose n (k - 1) * (n + 1 - k) := by
    simpa [show k - 1 + 1 = k by omega, show n - (k - 1) = n + 1 - k by omega]
      using Nat.choose_succ_right_eq n (k - 1)
  have hp_sub : p ∣ n + 1 - k := by
    have h2 : n + 1 - k = p * (n / p) := by have := Nat.div_add_mod n p; omega
    rw [h2]
    exact dvd_mul_right p (n / p)
  have hp_mul : p ∣ Nat.choose n k * k := by
    rw [hrec]
    exact dvd_mul_of_dvd_right hp_sub _
  have hp_ndvd_k : ¬ p ∣ k := fun h => by
    have := Nat.le_of_dvd (by omega) h
    omega
  have hp_ch : p ∣ Nat.choose n k := (hp.dvd_mul.mp hp_mul).resolve_right hp_ndvd_k
  exact dvd_trans hp_ch (Finset.dvd_lcm (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_n)))

private theorem prove_main : type_of% @OMA.S_oeis_a056606.main := by
  intro n hodd
  set L := (Finset.range (n + 1)).lcm (fun k => Nat.choose n k)
  have hL_pos : 0 < L := lcm_choose_pos n
  have h2_ndvd_L : ¬ 2 ∣ L := by
    rintro h2L
    obtain ⟨t, ht⟩ := hodd
    change rad L = 2 * t + 1 at ht
    have h2_dvd_rad : 2 ∣ rad L := Finset.dvd_prod_of_mem (fun p => p)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2L, by omega⟩)
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, n + 1 = 2 ^ m := by
    by_contra hnot
    exact h2_ndvd_L (two_dvd_lcm_of_not_pow_two fun m hm => hnot ⟨m, hm⟩)
  refine ⟨n, ?_⟩
  unfold a rad
  congr 1
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hp, hpL, _⟩
    obtain ⟨k, hk_mem, hpk⟩ := prime_dvd_finset_lcm (Finset.range (n + 1)) (fun k => Nat.choose n k) hp hpL
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    have hp_le_n : p ≤ n := hp.dvd_factorial.mp (hpk.trans
      ⟨k.factorial * (n - k).factorial, by linarith [Nat.choose_mul_factorial_mul_factorial hkn]⟩)
    have hp2 : 2 < p := by
      have := hp.two_le
      have hne2 : p ≠ 2 := fun h => h2_ndvd_L (h ▸ hpL)
      omega
    exact ⟨Nat.lt_succ_of_le hp_le_n, hp, hp2⟩
  · rintro ⟨hpn, hp, hp2⟩
    exact ⟨hp, odd_prime_dvd_lcm hm hp hp2 (Nat.lt_succ_iff.mp hpn), by omega⟩

end OMA.P_oeis_a056606

theorem OMA.solution : type_of% @OMA.S_oeis_a056606.main :=
  OMA.P_oeis_a056606.prove_main
