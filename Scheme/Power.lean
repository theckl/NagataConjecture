module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Over

/-!
Definition of powers of a scheme `X` over a base `Y`
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

open CategoryTheory Limits

/-
The `r`-fold product of a scheme `X` over the scheme `Y` with
itself.
-/
noncomputable def Scheme.PowerOver (X Y : Scheme) [X.Over Y] (r : ℕ) :
    Over Y :=
  ∏ᶜ fun _ : Fin r => Over.mk (X ↘ Y)

end AlgebraicGeometry
