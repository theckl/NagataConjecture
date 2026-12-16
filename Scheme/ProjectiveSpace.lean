module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Over

/-!
Definition of `n`-dimensional projective space over
commutative ring `R`
-/

@[expose] public section

namespace AlgebraicGeometry

open CategoryTheory

universe u

section
variable (R : CommRingCat.{u})

/-
Should be in [Mathlib.RingTheory.MvPolynomial.Homogeneous].
It does not block, or get blocked by other instances of
gradings, as the standard grading is part of the definition.
-/
noncomputable instance instGradedPolynomialRing {σ : Type*} :
    GradedRing (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra

noncomputable def projectiveSpace (n : ℕ) : Scheme :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n+1)) R)

noncomputable instance projectiveSpaceOver (n : ℕ) :
    (projectiveSpace R n).Over (Spec R) := by
  apply OverClass.ofHom
  exact AlgebraicGeometry.Proj.toSpecZero _ ≫
        Spec.map (CommRingCat.ofHom (algebraMap _ _))

end

end AlgebraicGeometry
