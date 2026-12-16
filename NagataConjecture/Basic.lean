/-
Copyright (c) 2026 Thomas Eckl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Eckl
-/
module

public import Mathlib.Basic.Complex.Basic
public import Scheme.ProjectiveSpace
public import Scheme.RationalPoint

/-!

# Statement of Nagata's Conjecture

We state Nagata's Conjecture.

-/

@[expose] public section

namespace AlgebraicGeometry

universe u

theorem NagataConjecture : ∀ r ≥ (10:ℕ),
    ∃ Z : VeryGeneralLocus ((projectiveSpace ↧ℂ 2).PowerOver (Spec ↧ℂ) r).left,
    ∀ (x : RatPointTuple ℂ (projectiveSpace ↧ℂ 2) r),
    areDistinct x -> IsVeryGeneral Z (ratPointOfRatPointTuple x) :=
  sorry

end AlgebraicGeometry
