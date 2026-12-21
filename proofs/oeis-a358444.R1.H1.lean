import OMAReductions.R_oeis_a358444_R1

-- Credit: @qwe75983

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

private theorem pos (n m : ℕ) (hm : m ∈ build n) : 0 < m := by
  induction n with
  | zero => simp [build] at hm; omega
  | succ n ih =>
    obtain ⟨z, hz, hp, _⟩ := step n
    rw [hz, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact hp
    · exact ih hm

end A358444

theorem OMA.solution : OMA.R_oeis_a358444_R1.H1 := by
  intro n _
  change 0 < (build n).reverse.getD (n - 1) 0
  have bound : n - 1 < (build n).reverse.length := by rw [A358444.len]; omega
  rw [List.getD_eq_getElem _ 0 bound]
  exact A358444.pos _ _ (List.mem_reverse.mp (List.getElem_mem bound))
