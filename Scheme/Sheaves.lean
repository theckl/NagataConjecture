import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!

# Standard examples of sheaves (not necessarily of 𝒪_X-modules)
# over schemes

-/

namespace AlgebraicGeometry

universe u

/-
Should be in [Mathlib.AlgebraicGeometry.Modules.Sheaf],
where it plays an important role.
-/
noncomputable def structureSheafOfModules (X : Scheme.{u}) :
    X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

def SheafOfFractionRings (X : Scheme.{u}) :
    TopCat.Sheaf RingCat ↑X.toPresheafedSpace := by
  sorry

end AlgebraicGeometry
