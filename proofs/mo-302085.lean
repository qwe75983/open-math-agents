import OMAStatements.S_mo_302085

namespace OMA.X_mo_302085
open Matrix OMA.S_mo_302085

def r2 : Quad := ⟨0, 1⟩

def G1 : Matrix I₂ I₂ Quad := !![1, 1; 0, 1]
def G2 : Matrix I₂ I₂ Quad := !![1, 0; 1, 1]
def G3 : Matrix I₂ I₂ Quad := !![1, r2; 0, 1]

theorem d1 : G1.det = 1 := by simp [G1, det_fin_two]
theorem d2 : G2.det = 1 := by simp [G2, det_fin_two]
theorem d3 : G3.det = 1 := by simp [G3, det_fin_two]

end OMA.X_mo_302085

open Matrix OMA.S_mo_302085 OMA.X_mo_302085 in
theorem OMA.solution : type_of% @OMA.S_mo_302085.main := by
  intro M
  constructor
  · intro h
    have k1 i j := congrFun (congrFun (h G1 d1) i) j
    have k2 i j := congrFun (congrFun (h G2 d2) i) j
    have k3 i j := congrFun (congrFun (h G3 d3) i) j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, tau, fromBlocks,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, G1, G2, G3, r2] at k1 k2 k3
    refine ⟨M (Sum.inl 0) (Sum.inl 0), M (Sum.inr 0) (Sum.inl 0), ?_⟩
    have := k1 (Sum.inl 0) (Sum.inl 0)
    have := k1 (Sum.inl 0) (Sum.inl 1)
    have := k1 (Sum.inl 0) (Sum.inr 0)
    have := k1 (Sum.inr 0) (Sum.inl 0)
    have := k1 (Sum.inr 0) (Sum.inl 1)
    have := k1 (Sum.inr 0) (Sum.inr 0)
    have := k2 (Sum.inl 0) (Sum.inl 0)
    have := k2 (Sum.inl 0) (Sum.inr 0)
    have := k2 (Sum.inr 0) (Sum.inl 0)
    have := k2 (Sum.inr 0) (Sum.inr 0)
    have := k3 (Sum.inl 0) (Sum.inl 1)
    have := k3 (Sum.inl 0) (Sum.inr 1)
    have := k3 (Sum.inr 0) (Sum.inl 1)
    have := k3 (Sum.inr 0) (Sum.inr 1)
    clear h k1 k2 k3
    simp at *
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [fromBlocks, scal, diagonal] <;> linarith
  · rintro ⟨a, b, rfl⟩ G _
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, tau, fromBlocks, scal,
        diagonal_apply] <;> fin_cases i <;> fin_cases j <;> simp <;> ring