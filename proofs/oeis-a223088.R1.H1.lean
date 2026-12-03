import OMAReductions.R_oeis_a223088_R1

-- Step oeis-a223088.R1.H1: hypothesis H1 of reduction oeis-a223088.R1
-- Credit: @Johnny-xuan

open OMA.S_oeis_a223088

def checkStep : ℕ → ℕ → Option ℕ
  | 0, x => some x
  | m + 1, x => if x = 82 then none else checkStep m (f x)

lemma checkStep_sound : ∀ m x y, checkStep m x = some y →
    f^[m] x = y ∧ ∀ k < m, f^[k] x ≠ 82
  | 0, x, y, h => by
      simp only [checkStep, Option.some.injEq] at h
      exact ⟨h, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | m + 1, x, y, h => by
      by_cases hx : x = 82
      · simp [checkStep, hx] at h
      · simp [checkStep, hx] at h
        obtain ⟨hy, hne⟩ := checkStep_sound m (f x) y h
        refine ⟨?_, ?_⟩
        · rw [Function.iterate_succ_apply]; exact hy
        · intro k hk
          cases k with
          | zero => exact hx
          | succ k' =>
              rw [Function.iterate_succ_apply]
              exact hne k' (Nat.lt_of_succ_lt_succ hk)

lemma chain_avoid {m₁ m₂ x y z : ℕ}
    (h1 : f^[m₁] x = y ∧ ∀ k < m₁, f^[k] x ≠ 82)
    (h2 : f^[m₂] y = z ∧ ∀ k < m₂, f^[k] y ≠ 82) :
    f^[m₁ + m₂] x = z ∧ ∀ k < m₁ + m₂, f^[k] x ≠ 82 := by
  refine ⟨?_, ?_⟩
  · rw [add_comm, Function.iterate_add_apply, h1.1, h2.1]
  · intro k hk
    by_cases hlt : k < m₁
    · exact h1.2 k hlt
    · have hk' : k = (k - m₁) + m₁ := by omega
      rw [hk', Function.iterate_add_apply, h1.1]
      exact h2.2 (k - m₁) (by omega)

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  have b1 := checkStep_sound 50 123 4651 (by decide)
  have b2 := checkStep_sound 50 4651 176751 (by decide)
  have b3 := checkStep_sound 50 176751 53739561 (by decide)
  have b4 := checkStep_sound 50 53739561 63824466 (by decide)
  have b5 := checkStep_sound 50 63824466 19405294284 (by decide)
  have b6 := checkStep_sound 49 19405294284 983336198610 (by decide)
  have hall := (chain_avoid (chain_avoid (chain_avoid (chain_avoid (chain_avoid b1 b2) b3) b4) b5) b6).2
  intro n hle hge
  have heq : a n = f^[n - 2] 123 := by
    unfold a
    have hsub : n - 1 = (n - 2) + 1 := by omega
    rw [hsub, Function.iterate_succ_apply]
    rfl
  have ha1 : a 1 = 82 := rfl
  rw [heq, ha1]
  exact hall (n - 2) (by omega)
