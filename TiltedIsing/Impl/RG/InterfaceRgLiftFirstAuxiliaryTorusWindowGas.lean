-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarDecorations

/-! # Restriction of the normalized torus gas to an anchored window -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) {n a b : ℕ+}
variable (hn : 3 ≤ (n : ℕ)) (M : HoneycombTorusMatching (diagonalLattice n a b))
variable (P : TorusPartialMatching (diagonalLattice n a b)) (root : P.liftSupport)

local notation "S₀" => interfaceMatchingSectorOf n a b hn M
local notation "s₀" => U.sectorEquiv.symm (interfaceMatchingSectorOf n a b hn M)
local notation "Face" => U.family.Plaquette (some s₀)

/-- The actual normalized blocks whose expanded footprints lie over the window. -/
abbrev AuxiliaryLiftFirstTorusWindowBlock :=
  {X : AuxiliaryLiftFirstNormalizedBlock S₀ //
    auxiliaryLiftFirstTriangleWindow X.val ⊆ P.liftSupport}

/-- Inclusion of the window blocks into the normalized carrier of the perturbation. -/
def auxiliaryLiftFirstWindowBlockEmbedding :
    AuxiliaryLiftFirstTorusWindowBlock hn M P ↪ AuxiliaryLiftFirstNormalizedBlock (U.sectorEquiv s₀) :=
  (Function.Embedding.subtype _).trans
    (Equiv.cast (congrArg AuxiliaryLiftFirstNormalizedBlock
      (U.sectorEquiv.apply_symm_apply S₀).symm)).toEmbedding

abbrev AuxiliaryLiftFirstTorusWindowLabel :=
  InterfaceLabelsOverPattern U.family s₀ (U.projectedCarrier (some s₀)) P root

abbrev AuxiliaryLiftFirstTorusWindowMark :=
  (Σ x : AuxiliaryLiftFirstTorusWindowLabel U hn M P root, ↥(auxiliaryReferenceMarkSites U s₀ x.val)) ⊕
    AuxiliaryLiftFirstTorusWindowLabel U hn M P root

/-- The ambient label of a mark with carrier in the anchored window. -/
def auxiliaryLiftFirstWindowMarkLabel :
    AuxiliaryLiftFirstTorusWindowMark U hn M P root → AuxiliaryNormalizedMarkLabel U s₀
  | .inl ⟨x, p⟩ => .inl ⟨x.val, p⟩
  | .inr x => .inr x.val

local notation "blockMap" => auxiliaryLiftFirstWindowBlockEmbedding U hn M P
local notation "markLabel" => auxiliaryLiftFirstWindowMarkLabel U hn M P root

/-- A reference mark needs no block. An interaction mark uses exactly a
finite family of window blocks satisfying the ambient overlap test. -/
def AuxiliaryLiftFirstTorusWindowMarkDecoration :
    AuxiliaryLiftFirstTorusWindowMark U hn M P root → Type
  | .inl _ => PUnit
  | .inr x => AuxiliaryLiftFirstWindowDecoration blockMap (fun J => J.Nonempty ∧
      ∀ B ∈ J, ¬ Disjoint (auxiliaryLiftFirstNormalizedBlockFootprint U s₀ B)
        (auxiliaryNormalizedMarkFootprint U s₀ (.inr x.val)))

/-- The same decoration viewed on the ambient normalized torus. -/
def auxiliaryLiftFirstWindowMarkDecoration :
    (m : AuxiliaryLiftFirstTorusWindowMark U hn M P root) →
    AuxiliaryLiftFirstTorusWindowMarkDecoration U hn M P root m →
    AuxiliaryLiftFirstNormalizedMarkDecoration U s₀ (markLabel m)
  | .inl _, d => d
  | .inr _, d => ⟨d.val.map blockMap, d.property⟩

/-- The torus gas with the exact ambient weights, restricted to normalized
blocks and label carriers in the window. -/
abbrev auxiliaryLiftFirstTorusWindowGas (t : ℝ) : GasData Face where
  Comp := AuxiliaryLiftFirstTorusWindowBlock hn M P
  Lab := AuxiliaryLiftFirstTorusWindowMark U hn M P root
  Mk := AuxiliaryLiftFirstTorusWindowMarkDecoration U hn M P root
  cf B := (auxiliaryLiftFirstNormalizedGasData U s₀ t).cf (blockMap B)
  lf m := (auxiliaryLiftFirstNormalizedGasData U s₀ t).lf (markLabel m)
  compat A B := (auxiliaryLiftFirstNormalizedGasData U s₀ t).compat (blockMap A) (blockMap B)
  compat_of_disjoint A B := (auxiliaryLiftFirstNormalizedGasData U s₀ t).compat_of_disjoint _ _
  cw B := Real.exp (-t * B.val.val.history.excess)
  mw m d := (auxiliaryLiftFirstNormalizedGasData U s₀ t).mw (markLabel m)
    (auxiliaryLiftFirstWindowMarkDecoration U hn M P root m d)
  req m := match m with
    | .inl _ => fun _ => ∅
    | .inr _ => fun d => d.val
  req_overlap := by
    rintro (m | m) d B hB
    · exact (Finset.notMem_empty _ hB).elim
    · exact d.property.2 _ (Finset.mem_map_of_mem blockMap hB)

end
end TiltedIsing.Impl.RG
