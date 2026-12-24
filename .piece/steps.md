# Steps of exercise-2

This piece is a made-up exercise that tests the writing tools: three statements, each with a
`sorry`. It is never filed, but finish the title and the description as for a real piece. It has
no roadmap text: the first line of the description stays `Roadmap: Exercise`. Change no other file.

| step | statement | how | ready lemma |
|---|---|---|---|
| 1 | `Int.sum_range_add_mul_succ_mul_two` | induction on `m` | `Finset.sum_range_succ` |
| 2 | `Int.sum_Ico_add_mul_succ_mul_two` | the sum over `a ≤ i < b` is the sum over `i < b` minus the sum over `i < a`, then step 1 twice | `Finset.sum_Ico_eq_sub` |
| 3 | `Int.sum_range_two_mul_ite_add_mul_succ` | induction on `m`: the `2 (m + 1)` terms are the `2 m` terms and two more, of which only the first counts | none, searched `sum_range_succ`, `sum_ite` |

Consumer: none, it is an exercise.

ask near sum_range_add_mul_succ_mul_two: `Nat.sum_range_add_mul_succ_mul_two` is for natural `n` and `c`; ours allows negative integers, which a cast of the natural statement does not reach
