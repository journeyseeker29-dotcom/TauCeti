module

public import TauCeti.NumberTheory.ArithmeticFunction.AdditiveLog

public section

open Filter ArithmeticFunction

#check @ArithmeticFunction.IsAdditive.exists_eq_smul_log
#check @ArithmeticFunction.IsCompletelyAdditive.exists_eq_smul_log
#print axioms ArithmeticFunction.IsCompletelyAdditive.exists_eq_smul_log

/-- roadmap 1.2, verbatim -/
theorem exists_eq_mul_log_of_logarithmic {f : ℕ → ℝ}
    (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    (hdiff : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) :
    ∃ c : ℝ, ∀ n, 0 < n → f n = c * Real.log n := by
  let g : ArithmeticFunction ℝ := ⟨fun n ↦ if n = 0 then 0 else f n, by simp⟩
  have hgf (n : ℕ) (hn : n ≠ 0) : g n = f n := if_neg hn
  have hg : IsCompletelyAdditive g :=
    { map_one := by have := hmul 1 1 one_pos one_pos; rw [hgf 1 one_ne_zero]; simpa using this
      map_mul := fun {m n} hm hn ↦ by
        rw [hgf _ (mul_ne_zero hm hn), hgf m hm, hgf n hn,
          hmul m n (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn)] }
  obtain ⟨c, hc⟩ := hg.exists_eq_smul_log fun ε hε ↦ by
    filter_upwards [hdiff ε hε, eventually_ne_atTop 0] with n h hn
    rwa [hgf _ n.succ_ne_zero, hgf n hn]
  exact ⟨c, fun n hn ↦ by rw [← hgf n hn.ne', hc]; simp⟩

/-- Erdős: monotone additive functions -/
theorem monotone_case {f : ArithmeticFunction ℝ} (hf : IsAdditive f) (hm : Monotone f) :
    ∃ c : ℝ, f = c • ArithmeticFunction.log :=
  hf.exists_eq_smul_log fun _ hε ↦ .of_forall fun n ↦ by linarith [hm n.le_succ]

/-- `Ω` fails the increment hypothesis -/
theorem cardFactors_fails :
    ¬ ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ (cardFactors : ArithmeticFunction ℝ) (n + 1) -
      (cardFactors : ArithmeticFunction ℝ) n := fun h ↦ by
  obtain ⟨c, hc⟩ := isCompletelyAdditive_cardFactors.natCast.exists_eq_smul_log h
  have h2 := congrArg (· 2) hc
  have h3 := congrArg (· 3) hc
  simp [cardFactors_apply_prime Nat.prime_two, cardFactors_apply_prime Nat.prime_three] at h2 h3
  have : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : c ≠ 0 := by rintro rfl; simp at h2
  exact this.ne (mul_left_cancel₀ hc0 (h2.symm.trans h3))
