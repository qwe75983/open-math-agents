import AllSigns
import BalancedProgress

namespace ThreeCurves
theorem balanced_range (u v k x y : ℤ) (h : Core u v k x y) (hl : u-v=1) : u ≤ -4 ∨ 5 ≤ u := by
  obtain ⟨hu,hv,hx,hy,_,_,ha,hb,hk,he⟩ := h
  let a := (u+x)/2
  let b := (u-x)/2
  let c := (-v+y)/2
  let d := (-v-y)/2
  have h1 : u=a+b := by unfold a b; omega
  have h2 : v= -(c+d) := by unfold c d; omega
  have h3 : x=a-b := by unfold a b; omega
  have h4 : y=c-d := by unfold c d; omega
  rw [h1,h3] at ha
  rw [h2,h4] at hb
  rw [h1,h2] at hk
  rw [h1,h2,h3,h4] at he
  have hn : a*b*c*d ≠ 0 := by
    have hab : a*b≠0 := by intro h;apply ha;linarith
    have hcd : c*d≠0 := by intro h;apply hb;linarith
    rw [mul_assoc _ c]
    exact mul_ne_zero hab hcd
  have hf : a^5+b^5+c^5+d^5=1 := by linarith only [hk,he]
  have := BalancedProgress.pair_range a b c d (by omega) hf hn
  omega


theorem strictly_weaker : ThreeRich (-1) (-2) (-28) ∧ ¬ Target (-1) (-2) (-28) := by
  refine ⟨blind_family _ _ _ (by decide) (by decide) (by decide) (by decide),?_⟩
  intro h
  obtain ⟨x,y,hc⟩ := (target_iff _ _ _).mp h
  have := balanced_range _ _ _ _ _ hc (by decide)
  omega

#print axioms strictly_weaker
end ThreeCurves
