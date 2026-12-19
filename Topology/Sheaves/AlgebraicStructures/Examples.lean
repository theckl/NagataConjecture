module

public import Topology.Sheaves.AlgebraicStructures.Def
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Categories of algebraic structures

The Stacks Project asserts at tag 007N that a list of categories,
each equipped with the obvious forgetful functor to `Type`, are
types of algebraic structures (Stacks 007L). At the moment, we only
need the category of (commutative) rings (with one), for which
the four required properties are direct typeclass synthesis, as
recorded in [Stacks.StacksFrontier.Topology.Sheaves.AlgebraicStructure.Examples].

-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

/-- The category of (commutative) rings is a type of
algebraic structures. -/
instance : AlgebraicStructureType CommRingCat.{w} where
  F := forget CommRingCat.{w}
  faithful := inferInstance
  hasLimits := inferInstance
  preservesLimits := inferInstance
  hasFilteredColimits := inferInstance
  preservesFilteredColimits := inferInstance
  reflectsIsomorphisms := inferInstance

end
