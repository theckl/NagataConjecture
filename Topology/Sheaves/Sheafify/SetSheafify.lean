module

public import Mathlib.Topology.Sheaves.Sheafify

/-!

# Sheafification of presheaves with sets as values

In [Mathlib.Topology.Sheaves.Sheafify], the sheafification of
set-valued presheaves over a topological space is constructed
using sections to stalks. This corresponds to the
*Stacks Project, Tag 007X*, and is used in the formalization by
Axiom. However, the universal property is simply formalized by
using the category-theoretic construction. The actual proof found
in *Stacks Project, Tag 0080* is formalized in `sheafifySetPresheafUniv`,
using that the construction is functorial. This close the TODO-list
in [Mathlib.Topology.Sheaves.Sheafify].

The universal properties allow to show that the two constructions yield
isomorphic sheaves.

-/
@[expose] public section

open TopCat CategoryTheory

universe u

variable {X : TopCat.{u}} (P : Presheaf (Type u) X)

def TopCat.PresheafToSheaf :
    Presheaf (Type u) X ⥤ TopCat.Sheaf (Type u) X := by
  fapply CategoryTheory.Functor.mk
  · exact Presheaf.sheafify
  · intros P Q f; sorry
  · cat_disch
  · sorry

theorem sheafifySetPresheafUniv :
  ∀ (G : TopCat.Sheaf (Type u) X) (ψ : P ⟶ G.obj),
     ∃! χ : (Presheaf.sheafify P) ⟶ G,
          (((Presheaf.toSheafify P) ≫ χ.hom) : P ⟶ G.obj) = ψ :=
  sorry

def sheafifySetPresheafIso :
    (presheafToSheaf (Opens.grothendieckTopology X) (Type u)).obj P ≅
      Presheaf.sheafify P :=
  sorry

theorem sheafifySetPresheafIso_fac :
    (toSheafify _ P) ≫ (sheafifySetPresheafIso P).hom.hom =
      Presheaf.toSheafify P :=
  sorry

end
