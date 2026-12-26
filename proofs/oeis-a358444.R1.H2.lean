import OMAReductions.R_oeis_a358444_R1

-- Credit: @qwe75983
-- First proof on main: @charlesbreeze (#330542).

/-!
# Greedy steps in A358444

Both entries used in the sum of squares are positive, so the sum itself
is a nontrivial divisor. Take a multiple exceeding the whole history.
-/

open OMA.S_oeis_a358444

namespace A358444

private theorem step (n : ℕ) :
    ∃ z, build (n + 1) = z :: build n ∧ 0 < z ∧ z ∉ build n := by
  have aux (k : ℕ) (x y : ℕ) (l : List ℕ) (he : build k = x :: y :: l)
      (hx : 0 < x) (hy : 0 < y) :
      ∃ z, build (k + 1) = z :: build k ∧ 0 < z ∧ z ∉ build k := by
    let s := y ^ 2 + x ^ 2
    have hs : 1 < s := Nat.add_le_add (Nat.pow_pos hy) (Nat.pow_pos hx)
    have hbig : (build k).sum < s * ((build k).sum + 1) :=
      Nat.lt_of_succ_le (Nat.le_mul_of_pos_left _ (by omega : 0 < s))
    have ex : {m : ℕ | 0 < m ∧ m ∉ build k ∧ 1 < Nat.gcd m s}.Nonempty := by
      refine ⟨s * ((build k).sum + 1), by omega, fun hm => ?_, ?_⟩
      · exact (Nat.not_le_of_lt hbig) (List.le_sum_of_mem hm)
      · rwa [Nat.gcd_eq_right (dvd_mul_right s _)]
    refine ⟨_, ?_, (Nat.sInf_mem ex).1, (Nat.sInf_mem ex).2.1⟩
    rw [build, he]
  have pair (k : ℕ) : ∃ x y l, build k = x :: y :: l ∧ 0 < x ∧ 0 < y := by
    induction k with
    | zero => exact ⟨2, 1, [], rfl, by decide, by decide⟩
    | succ k ih =>
      obtain ⟨x, y, l, he, hx, hy⟩ := ih
      obtain ⟨z, hz, hp, _⟩ := aux k x y l he hx hy
      exact ⟨z, x, y :: l, by rw [hz, he], hp, hx⟩
  obtain ⟨x, y, l, he, hx, hy⟩ := pair n
  exact aux n x y l he hx hy

private theorem len (n : ℕ) : (build n).reverse.length = n + 2 := by
  rw [List.length_reverse]
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨z, hz, _⟩ := step n
    rw [hz, List.length_cons, ih]

private theorem unique (n : ℕ) : (build n).Nodup := by
  induction n with
  | zero => simp [build]
  | succ n ih =>
    obtain ⟨z, hz, _, hf⟩ := step n
    rw [hz, List.nodup_cons]
    exact ⟨hf, ih⟩

-- Every term can be read from the same long history.
private theorem stable {i n : ℕ} (h : i ≤ n) :
    (build n).reverse.getD (i - 1) 0 = (build i).reverse.getD (i - 1) 0 := by
  induction h with
  | refl => rfl
  | @step n hn ih =>
    have bound : i - 1 < (build n).reverse.length := by rw [len]; exact Nat.lt_succ_of_le (((Nat.sub_le i 1).trans hn).trans (Nat.le_succ n))
    obtain ⟨z, hz, _⟩ := step n
    rw [hz, List.reverse_cons, List.getD_append _ _ _ _ bound]
    exact ih

end A358444

theorem OMA.solution : OMA.R_oeis_a358444_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := i + j
  have hi' : i ≤ k := Nat.le_add_right _ _
  have hj' : j ≤ k := Nat.le_add_left _ _
  have bi : i - 1 < (build k).reverse.length := by rw [A358444.len]; omega
  have bj : j - 1 < (build k).reverse.length := by rw [A358444.len]; omega
  rw [a, a, ← A358444.stable hi', ← A358444.stable hj',
    List.getD_eq_getElem _ 0 bi, List.getD_eq_getElem _ 0 bj] at he
  have := (List.nodup_reverse.mpr (A358444.unique k)).getElem_inj_iff.mp he
  omega
