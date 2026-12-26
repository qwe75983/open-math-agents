import OMAReductions.R_mo_496032_R1

-- Credit: @bigdegenenergy
-- Credit: @qwe75983

/-!
# Concatenation of smooth families of embeddings

Use two smooth clocks. The second clock stays at zero while the first
moves, and the first stays at one while the second moves. Adding the
two families and subtracting the common endpoint thus selects an original
slice at every time, without differentiating a piecewise definition.
-/

open scoped Manifold ContDiff
open OMA.S_mo_496032 Set Real

private theorem resetTime {S : Type} [TopologicalSpace S] [ChartedSpace E2 S]
    {F : ℝ → S → E3} (hF : SmoothFamily F)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    SmoothFamily (fun t => F (smoothTransition (r t))) := by
  let I := (𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))
  have hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × S => smoothTransition (r p.1)) :=
    (smoothTransition.contDiff.comp hr).contMDiff.comp contMDiff_fst
  have hp : ContMDiff I I ∞ (fun p : ℝ × S => (smoothTransition (r p.1), p.2)) :=
    hc.prodMk contMDiff_snd
  unfold SmoothFamily at *
  exact hF.comp hp.contMDiffOn fun p _ =>
    ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, mem_univ _⟩

theorem OMA.solution : OMA.R_mo_496032_R1.H3 := by
  intro S _ _
  dsimp only
  rintro f g h ⟨F, hF, hF0, hF1, eF⟩ ⟨G, hG, hG0, hG1, eG⟩
  let H := fun t : ℝ => F (smoothTransition (2*t)) + G (smoothTransition (2*t-1)) - g
  have left (t : ℝ) (ht : 2*t ≤ 1) : H t = F (smoothTransition (2*t)) := by
    simp [H, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht), hG0]
  have right (t : ℝ) (ht : 1 ≤ 2*t) : H t = G (smoothTransition (2*t-1)) := by
    simp [H, smoothTransition.one_of_one_le ht, hF1]
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · have h₁ := resetTime hF (r := fun t => 2*t) (by fun_prop)
    have h₂ := resetTime hG (r := fun t => 2*t-1) (by fun_prop)
    have hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ g := hF1 ▸ (eF 1 (by simp)).1.1
    unfold SmoothFamily at h₁ h₂ ⊢
    exact (h₁.add h₂).sub (hg.comp contMDiff_snd).contMDiffOn
  · rw [left 0 (by norm_num)]
    simpa using hF0
  · rw [right 1 (by norm_num), show (2:ℝ)*1-1 = 1 by norm_num, smoothTransition.one, hG1]
  · intro t _
    rcases le_total (2*t) 1 with ht | ht
    · rw [left t ht]
      exact eF _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    · rw [right t ht]
      exact eG _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
