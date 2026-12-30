/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Order

/-!
# Images of maximal subgroups

A surjective homomorphism sends a maximal subgroup containing its kernel to a maximal subgroup.
This gives the quotient step for arguments about maximal subgroups.
-/

public section

namespace Subgroup

/-- The image of a maximal subgroup containing the kernel of a surjective homomorphism is
maximal. -/
@[to_additive /-- The image of a maximal additive subgroup containing the kernel of a surjective
homomorphism is maximal. -/]
theorem isCoatom_map_of_ker_le {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) {M : Subgroup G} (hker : f.ker ≤ M) (hM : IsCoatom M) :
    IsCoatom (M.map f) := by
  refine (OrderEmbedding.ofMapLEIff (comap f) fun _ _ ↦
    comap_le_comap_of_surjective hf).isCoatom_of_map_top_of_image ?_ ?_
  · simpa only [OrderEmbedding.coe_ofMapLEIff] using comap_top f
  · simpa only [OrderEmbedding.coe_ofMapLEIff, comap_map_eq_self hker] using hM

end Subgroup
