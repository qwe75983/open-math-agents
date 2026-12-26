import OMAReductions.R_oeis_a374351_R1

-- Credit: @qwe75983
-- First proof on main: @charlesbreeze (#335281).

/-!
# Extending a primorial triple in A374351

Choose a prime strictly larger than both the history sum and the product
of the last two terms. The product of the missing primes up to that cutoff
is fresh, coprime to the older term, and fills the radical exactly.
-/

open OMA.S_oeis_a374351

namespace A374351

private theorem candidate (l : List ℕ) (hy : 0 < l.getD 1 0) (hx : 0 < l.getD 0 0) :
    0 < nextTerm l ∧ nextTerm l ∉ l := by
  let u := l.getD 1 0 * l.getD 0 0
  have hu : 0 < u := Nat.mul_pos hy hx
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (l.sum + u + 1)
  let s := (Finset.range (p + 1)).filter Nat.Prime
  have sub : u.primeFactors ⊆ s := by
    intro q hq
    obtain ⟨hq', hd, _⟩ := Nat.mem_primeFactors.mp hq
    have := Nat.le_of_dvd hu hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq'⟩
  let r := s \ u.primeFactors
  have hr (q : ℕ) (hq : q ∈ r) : q.Prime :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2
  have hpr : p ∈ r := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self p), prime⟩, fun h => ?_⟩
    have := Nat.le_of_dvd hu (Nat.mem_primeFactors.mp h).2.1
    omega
  let k := ∏ q ∈ r, q
  have hk : 0 < k := Finset.prod_pos fun q hq => (hr q hq).pos
  have hb : l.sum < k := by
    have hd : p ∣ k := Finset.dvd_prod_of_mem (fun q => q) hpr
    have := Nat.le_of_dvd hk hd
    omega
  have cop : Nat.Coprime k (l.getD 1 0) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro q hq
    apply (hr q hq).coprime_iff_not_dvd.mpr
    intro hd
    exact (Finset.mem_sdiff.mp hq).2 (Nat.mem_primeFactors.mpr
      ⟨hr q hq, dvd_mul_of_dvd_left hd _, hu.ne'⟩)
  have fill : (u * k).primeFactors = s := by
    rw [Nat.primeFactors_mul hu.ne' hk.ne', Nat.primeFactors_prod hr]
    exact Finset.union_sdiff_of_subset sub
  have ok : IsPrimorialNum (rad (u * k)) := by
    refine ⟨p, ?_⟩
    unfold rad
    rw [fill]
    rfl
  have ex : {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime m (l.getD 1 0) ∧
      IsPrimorialNum (rad (l.getD 1 0 * l.getD 0 0 * m))}.Nonempty :=
    ⟨k, hk, fun hm => (Nat.not_le_of_lt hb) (List.le_sum_of_mem hm), cop, ok⟩
  exact ⟨(Nat.sInf_mem ex).1, (Nat.sInf_mem ex).2.1⟩

private theorem valid (n : ℕ) : 0 < nextTerm (st n) ∧ nextTerm (st n) ∉ st n := by
  have pair (k : ℕ) : ∃ x y l, st k = x :: y :: l ∧ 0 < x ∧ 0 < y := by
    induction k with
    | zero => exact ⟨2, 1, [], rfl, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨x, y, l, he, hx, hy⟩ := ih
      rw [st, he]
      exact ⟨_, _, _, rfl, (candidate (x :: y :: l) hy hx).1, hx⟩
  obtain ⟨x, y, l, he, hx, hy⟩ := pair n
  rw [he]
  exact candidate _ hy hx

private theorem len (n : ℕ) : (st n).reverse.length = n + 2 := by
  rw [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih => rw [st, List.length_cons, ih]

private theorem unique (n : ℕ) : (st n).Nodup := by
  induction n with
  | zero => simp [st]
  | succ n ih => rw [st, List.nodup_cons]; exact ⟨(valid _).2, ih⟩

-- Every term can be read from the same long history.
private theorem stable {i n : ℕ} (h : i ≤ n) :
    (st n).reverse.getD (i - 1) 0 = (st i).reverse.getD (i - 1) 0 := by
  induction h with
  | refl => rfl
  | @step n hn ih =>
    have bound : i - 1 < (st n).reverse.length := by rw [len]; exact Nat.lt_succ_of_le (((Nat.sub_le i 1).trans hn).trans (Nat.le_succ n))
    rw [st, List.reverse_cons, List.getD_append _ _ _ _ bound]
    exact ih

end A374351

theorem OMA.solution : OMA.R_oeis_a374351_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := i + j
  have hi' : i ≤ k := Nat.le_add_right _ _
  have hj' : j ≤ k := Nat.le_add_left _ _
  have bi : i - 1 < (st k).reverse.length := by rw [A374351.len]; omega
  have bj : j - 1 < (st k).reverse.length := by rw [A374351.len]; omega
  rw [a, a, ← A374351.stable hi', ← A374351.stable hj',
    List.getD_eq_getElem _ 0 bi, List.getD_eq_getElem _ 0 bj] at he
  have := (List.nodup_reverse.mpr (A374351.unique k)).getElem_inj_iff.mp he
  omega
