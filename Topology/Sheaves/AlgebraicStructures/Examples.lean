module

public import Topology.Sheaves.AlgebraicStructures.Def
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.MonCat.Colimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Topology.Sheaves.Init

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

structure IsTypeOfAlgebraicStructure (C : Type u) [Category.{v} C]
    (F : C ⥤ Type v) : Prop where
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

/-- Package a `(C, F)` satisfying the predicate as the bundled `AlgebraicStructureType` that
carries the 007M tag. -/
noncomputable def IsTypeOfAlgebraicStructure.toAlgebraicStructureType
    {C : Type u} [Category.{v} C] {F : C ⥤ Type v}
    (h : IsTypeOfAlgebraicStructure C F) : AlgebraicStructureType.{v, u} :=
  haveI := h.faithful
  haveI := h.hasLimits
  haveI := h.preservesLimits
  haveI := h.hasFilteredColimits
  haveI := h.preservesFilteredColimits
  haveI := h.reflectsIsomorphisms
  { C := C, F := F }

/-- Conversely, the underlying `(C, F)` of a bundled type of algebraic structure satisfies the
predicate. -/
theorem AlgebraicStructureType.isTypeOfAlgebraicStructure (A : AlgebraicStructureType.{v, u}) :
    IsTypeOfAlgebraicStructure A.C A.F :=
  { faithful := inferInstance
    hasLimits := inferInstance
    preservesLimits := inferInstance
    hasFilteredColimits := inferInstance
    preservesFilteredColimits := inferInstance
    reflectsIsomorphisms := inferInstance }

/-- The category of (commutative) rings is a type of
algebraic structures. -/
theorem isTypeOfAlgebraicStructure_commRingCat :
    IsTypeOfAlgebraicStructure CommRingCat.{w} (forget CommRingCat.{w}) where
  faithful := inferInstance
  hasLimits := inferInstance
  preservesLimits := inferInstance
  hasFilteredColimits := inferInstance
  preservesFilteredColimits := inferInstance
  reflectsIsomorphisms := inferInstance

end
