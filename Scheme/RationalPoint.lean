module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Scheme.Power

/-!

# K-rational points of `K`-schemes

We include the definition of 'very general' which is only used
for `K`-rational points. The existence of a very general locus,
implicit in natural language usage, must be made explicit.

-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory Limits

section
variable (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec ↧K)]

abbrev RationalPoint : Type u :=
  Over.mk (CategoryStruct.id (Spec ↧K)) ⟶ Over.mk (X ↘ (Spec ↧K))

/- Tuples of `K`-rational points. -/
def RatPointTuple (r : ℕ) := Fin r → RationalPoint K X

/- A countable set of Zariski-closed subsets of a `K`-scheme `X`. -/
def VeryGeneralLocus := ℕ → TopologicalSpace.Closeds X

end

section
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec ↧K)]

def areDistinct {r : ℕ} (x : RatPointTuple K X r) :=
  Function.Injective x

lemma areDistinctPoints {r : ℕ} (x : RatPointTuple K X r) (i j : Fin r)
    (inj : areDistinct x) : i ≠ j → x i ≠ x j :=
  Function.Injective.ne inj

noncomputable def RatPointHom (x : RationalPoint K X) :
    Spec ↧K ⟶ X :=
  Over.Hom.left x

instance RatPointHom_eq (x : RationalPoint K X) :
    HomIsOver (RatPointHom x) (Spec ↧K) :=
  ⟨Over.w x⟩

/-
`K`-rational points of a `K`-scheme `X` correspond to closed
points of the topological space underlying `X`. The converse
(and one-to-one) is only true under extra assumptions on `X`
and `K`, see [Mathlib.AlgebraicGeometry.AlgClosed.Basic].
-/
noncomputable def pointOfRatPoint : RationalPoint K X → X :=
  -- `x : X` is the image of the only point of `Spec K`.
  fun x => RatPointHom x (IsLocalRing.closedPoint K)

/-
Copies part of proof of `pointEquivClosedPoint` in
[Mathlib.AlgebraicGeometry.AlgClosed.Basic].
-/
instance pointOfRatPoint_IsClosed (x : RationalPoint K X) :
    IsClosed {pointOfRatPoint x} := by
  let h := RatPointHom x
  have := isClosedImmersion_of_comp_eq_id _ _ (comp_over h _)
  have := h.isClosedEmbedding.isClosed_range
  rwa [Set.range_eq_singleton] at this
  exact fun x ↦ congr(h $(Subsingleton.elim _ _))

/-
Very general `K`-rational points on a `K`-scheme `X` are defined
as lying outside every Zariski-closed subset of a countable collection.
-/
abbrev IsVeryGeneral (Z : VeryGeneralLocus X) (x : RationalPoint K X) :=
  ∀ n : ℕ, pointOfRatPoint x ∉ Z n

/-
A tuple of `K`-rational points on `X` is defined to be very
general if the corresponding `K`-rational point on the `r`-fold
product of `X` is very general.
-/
noncomputable def ratPointOfRatPointTuple {r : ℕ} :
    RatPointTuple K X r →
    RationalPoint K (Scheme.PowerOver X (Spec ↧K) r).left :=
  fun x => Pi.lift x

end

end AlgebraicGeometry
