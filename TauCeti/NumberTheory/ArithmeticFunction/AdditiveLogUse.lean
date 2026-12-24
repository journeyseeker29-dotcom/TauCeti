module

public import TauCeti.NumberTheory.ArithmeticFunction.ErdosKataiMate
public import TauCeti.NumberTheory.ArithmeticFunction.CompletelyAdditive

/-! # Use test -/

public section

open Filter ArithmeticFunction

/-- the first theorem as stated -/
example : ∀ {f : ArithmeticFunction ℝ}, IsAdditive f →
    (∀ ε : ℝ, ε > 0 → ∀ᶠ n : ℕ in atTop, -ε ≤ f (n + 1) - f n) →
    ∃ c : ℝ, f = c • ArithmeticFunction.log :=
  @ArithmeticFunction.IsAdditive.exists_eq_smul_log

/-- the completely additive form -/
example {f : ArithmeticFunction ℝ} (hf : IsCompletelyAdditive f)
    (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) :
    ∃ c : ℝ, f = c • ArithmeticFunction.log :=
  hf.isAdditive.exists_eq_smul_log hinc

/-- with the converse: the hypotheses hold together exactly for multiples of `log` -/
theorem use_iff {f : ℕ → ℝ} :
    ((∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) ↔
    ∃ c : ℝ, ∀ n, 0 < n → f n = c * Real.log n := by
  refine ⟨fun h ↦ TauCeti.exists_eq_mul_log_of_logarithmic h.1 h.2, fun ⟨c, hc⟩ ↦ ⟨?_, ?_⟩⟩
  · intro m n hm hn
    rw [hc _ (Nat.mul_pos hm hn), hc _ hm, hc _ hn, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.2 hm.ne') (Nat.cast_ne_zero.2 hn.ne'), mul_add]
  · intro ε hε
    have hlim := Real.tendsto_log_nat_add_one_sub_log.const_mul c
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually_const_le (neg_lt_zero.2 hε), eventually_gt_atTop 0] with n h hn
    rw [hc _ n.succ_pos, hc _ hn, Nat.cast_add_one]
    linarith

/-- monotone case from the plain form -/
theorem use_monotone {f : ℕ → ℝ} (hmul : ∀ m n, 0 < m → 0 < n → f (m * n) = f m + f n)
    (hm : Monotone f) : ∃ c : ℝ, ∀ n, 0 < n → f n = c * Real.log n :=
  TauCeti.exists_eq_mul_log_of_logarithmic hmul
    fun _ hε ↦ .of_forall fun n ↦ by linarith [hm n.le_succ]
