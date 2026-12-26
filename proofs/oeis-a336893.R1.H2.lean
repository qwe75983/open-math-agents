import OMAReductions.R_oeis_a336893_R1

-- Credit: @mjkang-estrella (Codex)
-- Shorter proof below.
-- Credit: @qwe75983
-- First proof: @charlesbreeze (#328751).

/-!
# Injectivity of A336893

Append enough ones to make the digit sum a power of two. The resulting
concatenation ends in one, so the two numbers are coprime.
-/

open OMA.S_oeis_a336893

namespace A336893

private def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 10 * ones n

private theorem digits (n : ℕ) :
    (Nat.digits 10 (ones n)).sum = n ∧ n ≤ ones n := by
  induction n with
  | zero => simp [ones]
  | succ n ih =>
    rw [ones, Nat.digits_add 10 (by decide) 1 _ (by decide) (.inl (by decide)), List.sum_cons]
    omega

private theorem oddCat (l : List ℕ) (n : ℕ) : Odd (cat (l ++ [ones (n + 1)])) := by
  unfold cat
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ones,
    Nat.digits_add 10 (by decide) 1 _ (by decide) (.inl (by decide)), List.length_cons, pow_succ]
  refine ⟨cat l * 10 ^ (Nat.digits 10 (ones n)).length * 5 + 5 * ones n, ?_⟩
  unfold cat
  ring

private theorem valid (l : List ℕ) :
    OMA.S_oeis_a336893.next l ∉ l := by
  let e := digSum l + l.sum
  have high := Nat.lt_two_pow_self (n := e)
  let n := 2 ^ e - digSum l - 1
  let k := ones (n + 1)
  have big : l.sum < k := by have := (digits (n + 1)).2; omega
  have total : digSum (l ++ [k]) = 2 ^ e := by
    have h : digSum (l ++ [k]) = digSum l + (n + 1) := by
      simp [digSum, k, (digits (n + 1)).1]
    omega
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧ Nat.Coprime (digSum (l ++ [m])) (cat (l ++ [m]))}.Nonempty := by
    refine ⟨k, by omega, fun hm => (Nat.not_le_of_lt big) (List.le_sum_of_mem hm), ?_⟩
    rw [total]
    exact (Nat.coprime_two_left.mpr (oddCat l n)).pow_left e
  exact (Nat.sInf_mem h).2.1

private theorem earlier {i j : ℕ} (h : i < j) :
    OMA.S_oeis_a336893.next (L i) ∈ L j := by
  induction h with
  | refl => simp [L]
  | step _ ih => rw [L]; exact List.mem_append_left _ ih

end A336893

theorem OMA.solution : OMA.R_oeis_a336893_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  unfold a at he
  rcases lt_trichotomy (i-1) (j-1) with h | h | h
  · exact (A336893.valid _ (he ▸ A336893.earlier h)).elim
  · omega
  · exact (A336893.valid _ (he.symm ▸ A336893.earlier h)).elim
