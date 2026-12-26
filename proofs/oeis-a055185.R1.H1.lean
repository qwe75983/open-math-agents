import OMAReductions.R_oeis_a055185_R1

-- Credit: @qwe75983
-- First proof on main: @charlesbreeze (#330608).

/-!
# Distinct entries in A055185

Adapted from our seed-3 argument for A055179 (PR #330543).
Each new segment repeats the seed and prints its old count. These counts
grow strictly, so after n steps at least n distinct entries are available.
-/

open OMA.S_oeis_a055185

namespace A055185

private theorem persists {x i n : ℕ} (h : i ≤ n) (hx : x ∈ stage i) : x ∈ stage n := by
  induction h with
  | refl => exact hx
  | step _ ih => rw [stage]; exact List.mem_append_left _ ih

private def freq (i : ℕ) := (stage i).count 5

private theorem printed (i : ℕ) : 5 ∈ nextSegment (stage i) ∧ freq i ∈ nextSegment (stage i) := by
  have h : 5 ∈ (stage i).eraseDups :=
    List.mem_eraseDups.mpr (persists (Nat.zero_le i) (by simp [stage]))
  unfold nextSegment
  exact ⟨List.mem_flatMap.mpr ⟨5, h, by simp⟩, List.mem_flatMap.mpr ⟨5, h, by simp [freq]⟩⟩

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

private theorem pos (n x : ℕ) (hx : x ∈ stage n) : 0 < x := by
  induction n generalizing x with
  | zero => simp [stage] at hx; omega
  | succ n ih =>
    rw [stage, List.mem_append] at hx
    rcases hx with hx | hx
    · exact ih x hx
    · unfold nextSegment at hx
      obtain ⟨y, hy, h⟩ := List.mem_flatMap.mp hx
      have mem := List.mem_eraseDups.mp hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ih _ mem
      · exact List.count_pos_iff.mpr mem

end A055185

theorem OMA.solution : OMA.R_oeis_a055185_R1.H1 := by
  intro n hn
  change 0 < (stage (A055185.first n)).eraseDups.getD (n - 1) 0
  have h := A055185.enough n hn
  rw [List.getD_eq_getElem _ 0 h]
  exact A055185.pos _ _ (List.mem_eraseDups.mp (List.getElem_mem h))
