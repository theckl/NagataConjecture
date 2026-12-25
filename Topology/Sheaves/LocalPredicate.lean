module

public import Mathlib.Topology.Sheaves.LocalPredicate
public import Topology.Sheaves.PresheafOfFunctions

/-!
# Homomorphisms of presheaves of functions satisfying a local predicate

We construct homomorphisms of presheaves of functions satisfying
local predicates from implications between the predicates.

This can extend [Mathlib.Topology.Sheaves.LocalPredicate].

-/

@[expose] public section

noncomputable section

open TopologicalSpace TopCat Opposite CategoryTheory

open CategoryTheory.Limits CategoryTheory.Limits.Types

variable {X : TopCat}
variable {S T : X → Type u} (fx : Π {x : X}, S x → T x)
variable (P : PrelocalPredicate S) (Q : PrelocalPredicate T)

namespace TopCat

def subpresheafToTypes_predImpl :=
    ∀ {U : Opens ↑X} (s : (x : ↥U) → S ↑x),
          P.pred s → Q.pred (fun x => fx (s x))

def subpresheafToTypes_homOfImpl (impl : subpresheafToTypes_predImpl fx P Q) :
    subpresheafToTypes P ⟶ subpresheafToTypes Q := by
  fapply NatTrans.mk
  · intro U
    apply TypeCat.ofHom
    intro s
    exact ⟨fun x => fx (s.1 x), impl s.1 s.2⟩
  cat_disch

theorem subpresheafToTypes_homSquare (impl : subpresheafToTypes_predImpl fx P Q) :
    subpresheafToTypes.subtype P ≫ presheafToType_homOfMaps X fx =
    subpresheafToTypes_homOfImpl fx P Q impl ≫ subpresheafToTypes.subtype Q := by
  cat_disch


end TopCat
