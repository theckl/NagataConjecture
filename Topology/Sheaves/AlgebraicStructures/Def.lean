module

public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered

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

open CategoryTheory

universe v u

-- checkUnivs false positive: `C`, `inst_cat` and `F` use `u`/`v` separately, but they only
-- occur together in the structure's sort; always used with explicit universe arguments.
/-- A *type of algebraic structure* is a category `C` together with a functor
`F : C ⥤ Type v` to the category of sets which is faithful, preserves all
(small) limits, preserves filtered colimits, and reflects isomorphisms.

The objects of `C` live in universe `u` and its homs in universe `v`, and the target is
`Type v` so that the two size conditions are indexed by the same universe — see the module
docstring. -/
structure AlgebraicStructureType where
  /-- The underlying category. -/
  C : Type u
  /-- The category structure on `C`. -/
  [inst_cat : Category.{v} C]
  /-- The "forgetful" functor `F : C ⥤ Type v`. -/
  F : C ⥤ Type v
  /-- The functor `F` is faithful. -/
  [faithful : F.Faithful]
  /-- The category `C` has all (small) limits. -/
  [has_limits : Limits.HasLimits C]
  /-- The functor `F` preserves limits. -/
  [preserves_limits : Limits.PreservesLimits F]
  /-- The category `C` has filtered colimits. -/
  [has_filtered_colimits : Limits.HasFilteredColimits C]
  /-- The functor `F` preserves filtered colimits. -/
  [preserves_filtered_colimits : Limits.PreservesFilteredColimits F]
  /-- The functor `F` reflects isomorphisms. -/
  [reflects_iso : F.ReflectsIsomorphisms]

attribute [instance] AlgebraicStructureType.inst_cat
  AlgebraicStructureType.faithful
  AlgebraicStructureType.has_limits
  AlgebraicStructureType.preserves_limits
  AlgebraicStructureType.has_filtered_colimits
  AlgebraicStructureType.preserves_filtered_colimits
  AlgebraicStructureType.reflects_iso

end
