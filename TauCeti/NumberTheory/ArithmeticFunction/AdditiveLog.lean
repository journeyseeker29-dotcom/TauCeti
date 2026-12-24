/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import TauCeti.NumberTheory.ArithmeticFunction.CompletelyAdditive

/-!
# Additive functions with asymptotically nonnegative increments

A real additive arithmetic function `f` whose increments `f (n + 1) - f n` are eventually at least
`-ε` for every `ε > 0` is a constant multiple of the logarithm.

## Main results

* `ArithmeticFunction.IsAdditive.exists_eq_smul_log`: the theorem for additive functions, whose
  values add on coprime products.
* `ArithmeticFunction.IsCompletelyAdditive.exists_eq_smul_log`: the Erdős–Kátai–Máté theorem for
  completely additive functions.

## References

* T. Leinster, *Entropy and Diversity: The Axiomatic Approach*, Cambridge University Press, 2021,
  Theorem 1.2.2 and the remark on coprime products after it.
-/

public section

open Filter

namespace ArithmeticFunction

variable {f : ArithmeticFunction ℝ}

/-- If for every `ε > 0` the increments `f (n + 1) - f n` are eventually at least `-ε`, then so are
the increments `f (n + a) - f n` over a fixed step `a`. -/
private theorem eventually_sub_le_apply_add (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n)
    (a : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, f n - ε ≤ f (n + a) := by
  induction a generalizing ε with
  | zero => exact .of_forall fun n ↦ by simpa using hε.le
  | succ a ih =>
    filter_upwards [ih (half_pos hε),
      (tendsto_add_atTop_nat a).eventually (hinc _ (half_pos hε))] with n h₁ h₂
    linarith [add_assoc n a 1 ▸ h₂]

/-- If `f` is additive, its increments are eventually at least `-ε` for every `ε > 0`, and
`f M = 0` for some `M ≥ 2`, then `n ↦ f n + δ * log n` is bounded below for every `δ > 0`. -/
private theorem IsAdditive.exists_forall_le_add_mul_log (hf : IsAdditive f)
    (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) {M : ℕ} (hM : 2 ≤ M) (hfM : f M = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, ∀ n : ℕ, C ≤ f n + δ * Real.log n := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 <| (eventually_all_finset (Finset.range (M ^ 2))).2
    fun a _ ↦ eventually_sub_le_apply_add hinc a
      (mul_pos hδ (Real.log_pos (Nat.one_lt_cast.2 hM)))
  obtain ⟨C, hC⟩ := ((Finset.range (n₀ + M ^ 2)).image f).exists_ge
  refine ⟨C, fun n ↦ ?_⟩
  induction n using Nat.strong_induction_on with | _ n ih
  obtain hn | hn := lt_or_ge n (n₀ + M ^ 2)
  · exact (hC _ (Finset.mem_image_of_mem f (Finset.mem_range.2 hn))).trans
      (le_add_of_nonneg_right (mul_nonneg hδ.le (Real.log_natCast_nonneg n)))
  -- Write `n = M * m + a` with `m` coprime to `M` and `a < M ^ 2`.
  obtain ⟨m, a, hm0, ha, hmn, hm⟩ :
      ∃ m a, 0 < m ∧ a < M ^ 2 ∧ n = M * m + a ∧ M.Coprime m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show M ≤ n by nlinarith)
    exact ⟨M * (k / M ^ 2) + 1, k % M ^ 2, by omega, Nat.mod_lt _ (by positivity),
      by linarith [Nat.div_add_mod k (M ^ 2)], by simp⟩
  have h₁ := ih m (by nlinarith)
  have h₂ := hn₀ (M * m) (by omega) a (Finset.mem_range.2 ha)
  rw [hf.map_mul_of_coprime hm, hfM, zero_add, ← hmn] at h₂
  have h₃ : Real.log M + Real.log m ≤ Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hmn ▸ Nat.le_add_right _ _)
  linarith [mul_le_mul_of_nonneg_left h₃ hδ.le]

/-- If `f` is additive, its increments are eventually at least `-ε` for every `ε > 0`, and
`f M = 0` for some `M ≥ 2`, then `f N ≥ 0` for every `N`. -/
private theorem IsAdditive.apply_nonneg_of_apply_eq_zero (hf : IsAdditive f)
    (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) {M : ℕ} (hM : 2 ≤ M) (hfM : f M = 0)
    (N : ℕ) : 0 ≤ f N := by
  by_contra! hfN
  have hN : 2 ≤ N := (Nat.two_le_iff N).2
    ⟨by rintro rfl; simp at hfN, by rintro rfl; simp [hf.map_one] at hfN⟩
  have hlog : 0 < Real.log N := Real.log_pos (Nat.one_lt_cast.2 hN)
  obtain ⟨δ, hδ, hδN⟩ : ∃ δ > 0, δ * Real.log N = -f N / 4 :=
    ⟨-f N / 4 / Real.log N, div_pos (by linarith) hlog, div_mul_cancel₀ _ hlog.ne'⟩
  obtain ⟨C, hC⟩ := hf.exists_forall_le_add_mul_log hinc hM hfM hδ
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hinc (-f N / 4) (by linarith))
  -- Along `n ↦ N * n - 1` the function `f n + δ * log n` drops by at least `-f N / 2`.
  have key (j : ℕ) : ∃ n, n₀ ≤ n ∧ 0 < n ∧ N.Coprime n ∧ f n + δ * Real.log n ≤
      f (N * n₀ + 1) + δ * Real.log (N * n₀ + 1 : ℕ) + j * (f N / 2) := by
    induction j with
    | zero => exact ⟨N * n₀ + 1, by nlinarith, by omega, by simp, by simp⟩
    | succ j ih =>
      obtain ⟨n, hn, hn0, hcop, h⟩ := ih
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N * n by nlinarith)
      have h₁ := hn₀ m (by nlinarith)
      rw [← hm, hf.map_mul_of_coprime hcop] at h₁
      have hm0 : 0 < m := by nlinarith
      have h₂ : Real.log m ≤ Real.log N + Real.log n := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_of_succ_le hm.ge)
      refine ⟨m, by nlinarith, hm0, Nat.Coprime.coprime_mul_right (k := n) (hm ▸ by simp), ?_⟩
      push_cast at h ⊢
      linarith [mul_le_mul_of_nonneg_left h₂ hδ.le]
  obtain ⟨j, hj⟩ := exists_lt_nsmul (show 0 < -f N / 2 by linarith)
    (f (N * n₀ + 1) + δ * Real.log (N * n₀ + 1 : ℕ) - C)
  obtain ⟨n, -, -, -, h⟩ := key j
  linarith [hC n, nsmul_eq_mul j (-f N / 2) ▸ hj]

/-- If `f` is additive and its increments are eventually at least `-ε` for every `ε > 0`, then
`f M / log M ≤ f N / log N` for all `M, N ≥ 2`. -/
private theorem IsAdditive.div_log_le_div_log (hf : IsAdditive f)
    (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) {M N : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N) :
    f M / Real.log M ≤ f N / Real.log N := by
  have hlog {K : ℕ} (hK : 2 ≤ K) : 0 < Real.log K := Real.log_pos (Nat.one_lt_cast.2 hK)
  set c := f M / Real.log M
  have hg : IsAdditive (f - c • log) :=
    ⟨⟨fun hm hn hmn ↦ by simp [hf.map_mul hm hn hmn, Real.log_mul, hm, hn]; ring⟩,
      by simp [hf.map_one]⟩
  have hlim := Real.tendsto_log_nat_add_one_sub_log.const_mul c
  rw [mul_zero] at hlim
  have h := hg.apply_nonneg_of_apply_eq_zero (fun ε hε ↦ by
    filter_upwards [hinc _ (half_pos hε), hlim.eventually_le_const (half_pos hε)] with n h₁ h₂
    simp only [sub_apply, smul_apply, log_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    linarith) hM (by simp [c, (hlog hM).ne']) N
  simpa [le_div_iff₀ (hlog hN)] using h

/-- An additive real arithmetic function `f` such that for every `ε > 0` the increments
`f (n + 1) - f n` are eventually at least `-ε`, that is, `liminf (f (n + 1) - f n) ≥ 0` in the
extended reals, is a constant multiple of the logarithm. -/
theorem IsAdditive.exists_eq_smul_log (hf : IsAdditive f)
    (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) : ∃ c : ℝ, f = c • log := by
  refine ⟨f 2 / Real.log 2, ext fun n ↦ ?_⟩
  obtain rfl | rfl | hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · simp
  · simp [hf.map_one]
  have h := (hf.div_log_le_div_log hinc hn le_rfl).antisymm (hf.div_log_le_div_log hinc le_rfl hn)
  rw [Nat.cast_ofNat] at h
  simp [← h, (Real.log_pos (Nat.one_lt_cast.2 hn)).ne']

/-- **Erdős–Kátai–Máté theorem.** A completely additive real arithmetic function `f` such that for
every `ε > 0` the increments `f (n + 1) - f n` are eventually at least `-ε`, that is,
`liminf (f (n + 1) - f n) ≥ 0` in the extended reals, is a constant multiple of the logarithm. -/
theorem IsCompletelyAdditive.exists_eq_smul_log (hf : IsCompletelyAdditive f)
    (hinc : ∀ ε > 0, ∀ᶠ n in atTop, -ε ≤ f (n + 1) - f n) : ∃ c : ℝ, f = c • log :=
  hf.isAdditive.exists_eq_smul_log hinc

end ArithmeticFunction
