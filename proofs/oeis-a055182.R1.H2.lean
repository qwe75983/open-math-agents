import OMAReductions.R_oeis_a055182_R1

-- Credit: @qwe75983
-- First proof on main: @charlesbreeze (#330603).

/-!
# Distinct entries in A055182

Adapted from our seed-3 argument for A055179 (PR #330543).
Each new segment repeats the seed and prints its old count. These counts
grow strictly, so after n steps at least n distinct entries are available.
-/

open OMA.S_oeis_a055182

namespace A055182

private theorem persists {x i n : ℕ} (h : i ≤ n) (hx : x ∈ stage i) : x ∈ stage n := by
  induction h with
  | refl => exact hx
  | step _ ih => rw [stage]; exact List.mem_append_left _ ih

private def freq (i : ℕ) := (stage i).count 4

private theorem printed (i : ℕ) : 4 ∈ nextSegment (stage i) ∧ freq i ∈ nextSegment (stage i) := by
  have h : 4 ∈ (stage i).eraseDups :=
    List.mem_eraseDups.mpr (persists (Nat.zero_le i) (by simp [stage]))
  unfold nextSegment
  exact ⟨List.mem_flatMap.mpr ⟨4, h, by simp⟩, List.mem_flatMap.mpr ⟨4, h, by simp [freq]⟩⟩

private theorem growth : StrictMono freq := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp := List.count_pos_iff.mpr (printed i).1
  unfold freq
  simp only [stage, List.count_append]
  exact Nat.lt_add_of_pos_right hp

private noncomputable def first (n : ℕ) :=
  sInf {k : ℕ | n - 1 < (stage k).eraseDups.length}

private theorem enough (n : ℕ) (hn : 1 ≤ n) :
    n - 1 < (stage (first n)).eraseDups.length := by
  have sub : (Finset.range n).image freq ⊆ (stage n).eraseDups.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    apply List.mem_toFinset.mpr
    apply List.mem_eraseDups.mpr
    apply persists (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
    rw [stage]
    exact List.mem_append_right _ (printed i).2
  have h := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_image_of_injective _ growth.injective, Finset.card_range] at h
  have ex : {k : ℕ | n - 1 < (stage k).eraseDups.length}.Nonempty :=
    ⟨n, Nat.lt_of_lt_of_le (Nat.sub_lt hn (by decide)) h⟩
  exact Nat.sInf_mem ex

private theorem nodup (n : ℕ) (l : List ℕ) (h : l.length ≤ n) : l.eraseDups.Nodup := by
  induction n generalizing l with
  | zero =>
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this]
  | succ n ih =>
    cases l with
    | nil => simp
    | cons x xs =>
      rw [List.eraseDups_cons, List.nodup_cons]
      refine ⟨by simp [List.mem_eraseDups], ih _ ?_⟩
      exact (List.length_filter_le _ _).trans (Nat.le_of_succ_le_succ h)

private theorem extendsList {i n : ℕ} (h : i ≤ n) :
    ∃ l, (stage n).eraseDups = (stage i).eraseDups ++ l := by
  induction h with
  | refl => exact ⟨[], by rw [List.append_nil]⟩
  | @step n _ ih =>
    obtain ⟨l, hl⟩ := ih
    rw [stage, List.eraseDups_append, hl, List.append_assoc]
    exact ⟨_, rfl⟩

private theorem readAt {i n : ℕ} (hi : 1 ≤ i) (h : first i ≤ n) :
    i - 1 < (stage n).eraseDups.length ∧ (stage n).eraseDups.getD (i - 1) 0 = a i := by
  obtain ⟨l, hl⟩ := extendsList h
  have b := enough i hi
  rw [hl, List.length_append, List.getD_append _ _ _ _ b]
  exact ⟨Nat.lt_of_lt_of_le b (Nat.le_add_right _ _), rfl⟩

end A055182

open A055182

theorem OMA.solution : OMA.R_oeis_a055182_R1.H2 := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := A055182.first i + A055182.first j
  obtain ⟨bi, ei⟩ := readAt (i := i) (n := k) hi (Nat.le_add_right _ _)
  obtain ⟨bj, ej⟩ := readAt (i := j) (n := k) hj (Nat.le_add_left _ _)
  rw [← ei, ← ej, List.getD_eq_getElem _ 0 bi, List.getD_eq_getElem _ 0 bj] at he
  have := (A055182.nodup _ (stage k) le_rfl).getElem_inj_iff.mp he
  omega
