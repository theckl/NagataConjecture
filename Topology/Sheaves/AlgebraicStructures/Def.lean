module

public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

import Batteries.Tactic.Instances

/-!
# Stacks 007M — types of algebraic structure

Tag 007M defines a *type of algebraic structure*: a category `C` together with a functor
`F : C ⥤ Sets` such that

1. `F` is faithful,
2. `C` has limits and `F` commutes with limits,
3. `C` has filtered colimits and `F` commutes with them, and
4. `F` reflects isomorphisms.

The definition is taken from
[Stacks.StacksFrontier.Topology.Sheaves.AlgebraicStructure.Defs]
of AxiomMath.

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

-- checkUnivs false positive: `C`, `inst_cat` and `F` use `u`/`v` separately, but they only
-- occur together in the structure's sort; always used with explicit universe arguments.
/-- A *type of algebraic structure* is a category `C` together with a functor
`F : C ⥤ Type v` to the category of sets which is faithful, preserves all
(small) limits, preserves filtered colimits, and reflects isomorphisms.

The objects of `C` live in universe `u` and its homs in universe `v`, and the target is
`Type v` so that the two size conditions are indexed by the same universe. -/
class AlgebraicStructureType (C : Type u) [Category.{v} C]
  where
  F : C ⥤ Type v
  /-- The forgetful functor `F` is faithful. -/
  faithful : F.Faithful
  /-- The category `C` has all (small) limits. -/
  hasLimits : HasLimitsOfSize.{v, v} C
  /-- The forgetful functor `F` preserves all (small) limits. -/
  preservesLimits : PreservesLimitsOfSize.{v, v} F
  /-- The category `C` has all (small) filtered colimits. -/
  hasFilteredColimits : HasFilteredColimitsOfSize.{v, v} C
  /-- The forgetful functor `F` preserves all filtered colimits. -/
  preservesFilteredColimits : PreservesFilteredColimits F
  /-- The forgetful functor `F` reflects isomorphisms. -/
  reflectsIsomorphisms : F.ReflectsIsomorphisms

attribute [instance] AlgebraicStructureType.faithful
  AlgebraicStructureType.hasLimits
  AlgebraicStructureType.preservesLimits
  AlgebraicStructureType.hasFilteredColimits
  AlgebraicStructureType.preservesFilteredColimits
  AlgebraicStructureType.reflectsIsomorphisms

end
