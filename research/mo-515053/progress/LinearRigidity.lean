import Mathlib

/-! Rigidity of linear substitutions of a diagonal quintic. -/
namespace QuinticRigidity
open Finset
variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin n → ℚ
def F (x : Vec n) : ℚ := ∑ i, x i ^ 5
def D (x y : Vec n) : ℚ := ∑ i, x i ^ 4 * y i
def basis (i : Fin n) : Vec n := fun j => if j = i then 1 else 0

lemma D_left (i : Fin n) (x : Vec n) : D (basis i) x = x i := by
  simp [D, basis, ite_pow, ite_mul]

lemma D_right (i : Fin n) (x : Vec n) : D x (basis i) = x i ^ 4 := by
  simp [D, basis, mul_ite]

lemma polarization (x y : Vec n) :
    60 * D x y = 8*(F (x+y) - F (x-y)) -
    (F (x+(2:ℚ) • y) - F (x-(2:ℚ) • y)) + 48*F y := by
  unfold F D
  simp only [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma mixed (T : Vec n →ₗ[ℚ] Vec n) (h : ∀ z, F (T z) = F z) (x y : Vec n) :
    D (T x) (T y) = D x y := by
  have he := polarization (T x) (T y)
  simp only [← map_smul, ← map_add, ← map_sub, h] at he
  linarith [polarization x y]

lemma injective (T : Vec n →ₗ[ℚ] Vec n) (h : ∀ z, F (T z) = F z) :
    Function.Injective T := by
  intro x y hx
  funext i
  rw [← D_left i x, ← D_left i y, ← mixed T h, ← mixed T h (basis i) y, hx]

lemma binary (c d : ℚ) (h : c=d^4) (k : d=c^4) : c=0 ∨ c=1 := by
  have hc : 0 ≤ c := h.symm ▸ (by positivity : 0 ≤ d^4)
  have hm : c^16 = c := by
    calc
      _ = (c^4)^4 := by ring
      _ = c := by rw [← k, ← h]
  rcases hc.eq_or_lt with hz | hz
  · exact Or.inl hz.symm
  · right
    rcases lt_trichotomy c 1 with hl|he|hg
    · have hh : c^16 < c^1 := pow_lt_pow_right_of_lt_one₀ hz hl (by decide)
      rw [hm, pow_one] at hh
      exact (lt_irrefl _ hh).elim
    · exact he
    · have hh : c^1 < c^16 := pow_lt_pow_right₀ hg (by decide)
      rw [hm, pow_one] at hh
      exact (lt_irrefl _ hh).elim

lemma entries (T : Vec n →ₗ[ℚ] Vec n) (h : ∀ z, F (T z) = F z) (i j : Fin n) :
    T (basis j) i = 0 ∨ T (basis j) i = 1 := by
  have hs : Function.Surjective T :=
    (LinearMap.injective_iff_surjective).mp (injective T h)
  obtain ⟨z,hz⟩ := hs (basis i)
  have h1 := mixed T h z (basis j)
  have h2 := mixed T h (basis j) z
  rw [hz,D_left,D_right] at h1
  rw [hz,D_right,D_left] at h2
  exact binary _ _ h1 h2.symm

lemma column (T : Vec n →ₗ[ℚ] Vec n) (h : ∀ z, F (T z) = F z) (j : Fin n) :
    ∃ i, T (basis j) = basis i := by
  have hw : F (T (basis j)) = 1 := by rw [h]; simp [F,basis,ite_pow]
  have hne : ∃ i, T (basis j) i ≠ 0 := by
    by_contra! hz
    simp [F,hz] at hw
  obtain ⟨i,hi⟩ := hne
  have hone := (entries T h i j).resolve_left hi
  refine ⟨i,?_⟩
  funext k
  by_cases hk : k=i
  · simpa [basis,hk] using hone
  · simp only [basis, if_neg hk]
    by_contra hn
    have htwo := (entries T h k j).resolve_left hn
    have hle : (∑ r ∈ ({k,i} : Finset (Fin n)), (T (basis j) r)^5) ≤ F (T (basis j)) := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro r _ _
      rcases entries T h r j with e|e <;> rw [e] <;> norm_num
    rw [hw, sum_pair hk, hone, htwo] at hle
    norm_num at hle

theorem rigid (T : Vec n →ₗ[ℚ] Vec n) (h : ∀ z, F (T z) = F z) :
    ∃ σ : Equiv.Perm (Fin n), ∀ z i, T z (σ i) = z i := by
  choose p hp using column T h
  have hi : Function.Injective p := by
    intro i j eq
    have hh : basis i = basis j := injective T h (by rw [hp,hp,eq])
    by_contra hn
    have := congrFun hh i
    simp [basis,hn] at this
  refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi), ?_⟩
  intro z i
  have he := mixed T h (basis i) z
  rw [hp,D_left,D_left] at he
  exact he

end QuinticRigidity
#print axioms QuinticRigidity.rigid
