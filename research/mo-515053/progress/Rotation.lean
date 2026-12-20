import Runge

/-! A negative real value for every positive iterate, uniform in the index. -/
namespace Runge
open Real
set_option maxHeartbeats 2000000

def stepR (u : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((2*u+1)*z.1 + 2*(u+1)*z.2, 2*u*z.1+(2*u+1)*z.2)

def baseR (i : Bool) (u : ℝ) : ℝ × ℝ :=
  if i then ((u+1)^2+1,(u+1)^2) else (u^2,u^2+1)

def prodR (i : Bool) (n : ℕ) (u : ℝ) :=
  let z := (stepR u)^[n] (baseR i u)
  (2*z.1-u^2)*(2*z.2-(u+1)^2)

theorem compatible (i : Bool) (n : ℕ) (u : ℤ) :
    prodR i n u = (prod i n u : ℝ) := by
  have h : (stepR (u:ℝ))^[n] (baseR i u) =
      (((orb i n u).1 : ℝ), ((orb i n u).2 : ℝ)) := by
    unfold orb
    induction n with
    | zero => cases i <;> simp [base,baseR]
    | succ k ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
      simp [stepR,CertificateBridge.step]
  unfold prodR prod
  rw [h]
  simp

theorem rotate (u t : ℝ) (ht : cos t = 2*u+1) (z : ℝ × ℝ) (n : ℕ) :
    let w := (stepR u)^[n] z
    sin t * w.1 = cos (n*t) * (sin t*z.1) + sin (n*t) * (2*(u+1)*z.2) ∧
    2*(u+1) * w.2 = cos (n*t) * (2*(u+1)*z.2) - sin (n*t) * (sin t*z.1) := by
  have h : 2*(u+1)*(2*u) = -(sin t)^2 := by
    have := sin_sq_add_cos_sq t
    rw [ht] at this
    linarith
  induction n with
  | zero => simp
  | succ k ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply',Nat.cast_succ,add_mul,one_mul,cos_add,sin_add,ht]
    let w := (stepR u)^[k] z
    change sin t * (stepR u w).1 = _ ∧ 2*(u+1)*(stepR u w).2 = _
    simp only [stepR]
    constructor
    · linear_combination (2*u+1)*ih.1 + sin t*ih.2
    · unfold w
      linear_combination (2*u+1)*ih.2 - sin t*ih.1 + ((stepR u)^[k] z).1*h

theorem negative (i : Bool) (n : ℕ) (hn : 1 ≤ n) : ∃ u : ℝ, prodR i n u < 0 := by
  let t : ℝ := (π/2) / n
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ π/2 := div_le_self (by positivity) hn'
  have hnt : (n:ℝ)*t = π/2 := by unfold t; field_simp
  have hc : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith,ht'⟩
  have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  let u := (cos t-1)/2
  have hu : -(1/2:ℝ) ≤ u := by unfold u; linarith
  have hu' : u ≤ 0 := by unfold u; linarith [cos_le_one t]
  have hv : 0 < u+1 := by linarith
  have h2 : u^2 ≤ 1/4 := by nlinarith
  have h3 : 1/4 ≤ (u+1)^2 := by nlinarith
  let z := baseR i u
  let w := (stepR u)^[n] z
  have hz : 0 ≤ z.1 ∧ 1/4 ≤ z.2 := by
    cases i <;> simp only [z,baseR,Bool.false_eq_true,↓reduceIte] <;> constructor <;> nlinarith
  have h := rotate u t (by unfold u; ring) z n
  dsimp only at h
  rw [hnt,Real.sin_pi_div_two,Real.cos_pi_div_two] at h
  change sin t * w.1 = _ ∧ 2*(u+1)*w.2 = _ at h
  have hx : 1/4 ≤ w.1 := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [h.1, sin_le_one t, hz.2, mul_nonneg (show 0 ≤ 2*u+1 by linarith)
      (show 0 ≤ z.2 by linarith [hz.2])]
  have hy : w.2 ≤ 0 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(u+1) by positivity)
    linarith only [h.2,mul_nonneg hs.le hz.1]
  exact ⟨u,mul_neg_of_pos_of_neg (show 0 < 2*w.1-u^2 by linarith)
    (show 2*w.2-(u+1)^2 < 0 by linarith)⟩

theorem not_square (i : Bool) (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ f : ℝ → ℝ, ∀ u, prodR i n u = (f u)^2 := by
  rintro ⟨f,h⟩
  obtain ⟨u,hu⟩ := negative i n hn
  rw [h] at hu
  exact (sq_nonneg _).not_gt hu

#print axioms compatible
#print axioms not_square
end Runge
