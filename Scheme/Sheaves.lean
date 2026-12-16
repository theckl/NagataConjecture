module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!

# Standard examples of sheaves (not necessarily of 𝒪_X-modules)
# over schemes

-/

@[expose] public section

namespace AlgebraicGeometry

universe u

/-
Should be in [Mathlib.AlgebraicGeometry.Modules.Sheaf],
where it plays an important role.
-/
noncomputable def unitSheafOfModules (X : Scheme.{u}) :
    X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def SheafOfFractionRings (X : Scheme.{u}) :
    TopCat.Sheaf CommRingCat ↑X.toPresheafedSpace := by
  sorry

end AlgebraicGeometry
