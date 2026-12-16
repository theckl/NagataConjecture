module

public import Scheme.Sheaves

/-!

# Invertible sheaves over schemes

-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

class IsInvertible {X : Scheme.{u}} (ℒ : X.Modules) where
  loc_free : ∀ (x : X), ∃ (U : X.Opens), (x ∈ U → IsIsomorphic
    (ℒ.restrict U.ι) ((structureSheafOfModules X).restrict U.ι))

instance structureSheaf_IsInvertible (X : Scheme.{u}) :
    IsInvertible (structureSheafOfModules X) := by
  apply IsInvertible.mk
  intro x
  use ⊤
  intro xT
  exact ⟨CategoryTheory.Iso.refl _⟩

end AlgebraicGeometry
