module

public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.PreservesSheafification
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Sheafify
public import Topology.Sheaves.AlgebraicStructures.Def

/-!
# Sheafification of a presheaf with values in a type of algebraic structure

Let `X` be a topological space and let `(C, F)` be a *type of algebraic structure*
(`AlgebraicStructureType`, Stacks Tag 007M, in
[Topology.Sheaves.AlegberaicStructures.Def]). Every `C`-valued
presheaf on `X` then has a sheafification (defined as an instance),
taking underlying sets commutes with it, and it satisfies a universal
property equivalent to left adjointness.

This is taken and adapted from Axiom's [StacksFrontier.Topology.Sheaves.Sheafify.AlgebraicStructure]
-/

@[expose] public section

open TopCat CategoryTheory Limits TopologicalSpace

universe u

namespace AlgebraicStructureType

section
variable (C : Type u) [Category.{u, u} C] [AlgebraicStructureType C]

/-- Morphisms of `C` act as functions on the underlying sets, injectively because `F`
is faithful in an `AlgebraicStructureType`.  This is the `FunLike` structure underlying
`concreteCategory`. -/
@[reducible] def homFunLike :
    ∀ (Z W : C), FunLike (Z ⟶ W) (F.obj Z) (F.obj W) :=
  fun _ _ =>
  { coe := fun g => F.map g
    coe_injective := fun {_ _} h =>
               F.map_injective (by ext z; exact congrFun h z) }

/-- A type of algebraic structure on `C` and `F` makes `C` a concrete category,
with the bundled functions between objects being the morphisms of `C` themselves.
This is set up so that `forget C = F` holds by `rfl`, which is how the instances
required by Mathlib's sheafification machinery are transported from `F`. -/
@[reducible] def concreteCategory :
    letI := homFunLike C; ConcreteCategory.{u} C (fun Z W => Z ⟶ W) :=
  letI := homFunLike C
  { hom := fun g => g
    ofHom := fun g => g
    hom_ofHom := fun _ => rfl
    ofHom_hom := fun _ => rfl
    id_apply := fun {Z} z =>
      show F.map (𝟙 Z) z = z by rw [F.map_id]; rfl
    comp_apply := fun {Z W V} g h z =>
      show F.map (g ≫ h) z = F.map h (F.map g z) by
        rw [F.map_comp]; rfl }

/-- **Stacks Tag 0087.**

Let `X` be a topological space, the category `C` a type of algebraic
structure with forgetful functor `F`. Then every presheaf `P` on `X`
with values in `C` can be sheafified, and the sheafified presheaf
`P^#` has the following properties that are deduced from left adjointness:

1. The underlying presheaf of sets of `P^#` can be identified with the
   sheafification of the underlying presheaf of sets of `P`:
   there is an isomorphism `e` from
   `sheafify J (P ⋙ F)` to `P^# ⋙ F` under `P ⋙ F`, i.e. one satisfying
   `toSheafify J (P ⋙ F) ≫ e.hom = whiskerRight η F`;
2. every morphism `ψ : P ⟶ G` into a `C`-valued sheaf `G` factors uniquely as
   `P ⟶ P^# ⟶ G`. -/
instance (X : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology X) C := by
  let := homFunLike C
  let := concreteCategory C
  have h1 : PreservesLimits (forget C) :=
    inferInstanceAs (PreservesLimits F)
  have h2 : (forget C).ReflectsIsomorphisms := inferInstanceAs F.ReflectsIsomorphisms
  have h3 : PreservesFilteredColimits (forget C) :=
    inferInstanceAs (PreservesFilteredColimits F)
  exact inferInstance

@[reducible]
noncomputable def presheafToSheaf_obj {X : TopCat.{u}} (P : Presheaf C X) :
    Sheaf (Opens.grothendieckTopology X) C :=
  (presheafToSheaf (Opens.grothendieckTopology X) C).obj P

noncomputable def sheafifyForgetIso {X : TopCat.{u}} (P : Presheaf C X) :
    sheafify (Opens.grothendieckTopology X) (P ⋙ F) ≅
    (presheafToSheaf_obj C P).obj ⋙ F := by
  let := homFunLike C
  let := concreteCategory C
  have h1 : PreservesLimits (forget C) := inferInstanceAs (PreservesLimits F)
  have h2 : (forget C).ReflectsIsomorphisms := inferInstanceAs F.ReflectsIsomorphisms
  have h3 : PreservesFilteredColimits (forget C) :=
    inferInstanceAs (PreservesFilteredColimits F)
  set J := Opens.grothendieckTopology X with hJ
  exact sheafifyComposeIso J F P

theorem sheafifyForgetIso_fac {X : TopCat.{u}} (P : Presheaf C X) :
    toSheafify (Opens.grothendieckTopology X) (P ⋙ F) ≫
                                  (sheafifyForgetIso C P).hom =
      Functor.whiskerRight (toSheafify _ P) F := by
  let := homFunLike C
  let := concreteCategory C
  have h1 : PreservesLimits (forget C) := inferInstanceAs (PreservesLimits F)
  have h2 : (forget C).ReflectsIsomorphisms := inferInstanceAs F.ReflectsIsomorphisms
  have h3 : PreservesFilteredColimits (forget C) :=
    inferInstanceAs (PreservesFilteredColimits F)
  set J := Opens.grothendieckTopology X with hJ
  exact sheafComposeIso_hom_fac J F P

theorem sheafifyUniv {X : TopCat.{u}} (P : Presheaf C X) :
    ∀ (G : Sheaf (Opens.grothendieckTopology X) C) (ψ : P ⟶ G.obj),
        ∃! χ : (presheafToSheaf_obj _ P) ⟶ G,
          (toSheafify _ P) ≫ χ.hom = ψ := by
  set J := Opens.grothendieckTopology X with hJ
  intros G ψ
  exact ((sheafificationAdjunction J C).homEquiv P G).bijective.existsUnique ψ

end

end AlgebraicStructureType
