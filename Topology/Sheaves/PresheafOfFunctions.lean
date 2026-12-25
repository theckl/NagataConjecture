module

public import Mathlib.Topology.Sheaves.PresheafOfFunctions

/-!
# Homomorphisms of presheaves of functions

We construct homomorphisms of presheaves of functions on a topological
space `X` from maps between the sets/types associated to a point
`x` in `X`.

This can be used as in extension of
[Mathlib.Topology.Sheaves.PresheafOfFunctions].

-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

namespace TopCat

variable (X : TopCat) {S T : ↑X → Type u}

def presheafToType_homOfMaps (fx : Π {x : X}, S x → T x) :
    X.presheafToTypes S ⟶ X.presheafToTypes T := by
  fapply NatTrans.mk
  · intro U
    apply TypeCat.ofHom
    intros s x
    exact fx (s x)
  cat_disch

end TopCat
