-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryRowCover
public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryContactWindow
public import TiltedIsing.Impl.Interface.InterfaceLiftFirstAuxiliaryCost
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorRowEnlargement

/-! # Actual enlarged windows of revised marked terms -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Interface.MarkedGas
  TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

variable {C₀ : ℕ} (U : InterfacePerturbation C₀) (s : U.family.Sector)
local notation "S₀" => U.sectorEquiv s
local notation "Ref" => interfacePerturbedContactFaces U s (auxiliaryReference S₀)
local notation "Tiles" => PeriodicTile (InterfaceMatchingSector.n S₀)
  (InterfaceMatchingSector.Θ₁ S₀) (InterfaceMatchingSector.Θ₂ S₀)
local notation "φ" => surfacePlaquetteImage (auxiliaryReference S₀)

/-- The retained rows of an actual revised term define its finite periodic
stack enlargement. It contains the raw tile pattern and is contained in
the reference matching (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstGas_retainedEnlargement (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let I := AuxiliaryLiftFirstLongSlots U s t g L
    ∃ (_ : Fintype I) (J : I → StraightRow) (f : ∀ i, Fin (J i).length ↪ ↥Ref) (W : Finset Tiles),
      (∀ i, AuxiliaryLiftFirstRowReadsSlot U s t g L i (J i) (f i) ∧
        (↑(J i).tiles : Set (HexVertex × HexVertex)) ⊆ φ ∧
        Set.InjOn (projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) ((J i).tiles : Set _)) ∧
      (W : Set Tiles) = periodicStackEnlargement (S₀).n (S₀).Θ₁ (S₀).Θ₂ φ
        (auxiliaryLiftFirstGasPatternTiles U s t g) (fun i => .inr (J i)) L R ∧
      auxiliaryLiftFirstGasPatternTiles U s t g ⊆ W ∧ W ⊆ canonicalMatchingTiles (S₀).matching := by
  intro I
  obtain ⟨hI, J, f, hJ, hsub⟩ := auxiliaryLiftFirstGas_retainedRowCover U s t g L hL
  let : Fintype I := hI
  let T := auxiliaryLiftFirstGasPatternTiles U s t g
  let pieces : I → StackCoverPiece := fun i => .inr (J i)
  let A := periodicStackEnlargement (S₀).n (S₀).Θ₁ (S₀).Θ₂ φ T pieces L R
  have hrows (i : I) : ((J i).tiles : Set _) ⊆ φ := by
    apply auxiliaryProjectedRow_subset_reference S₀
    intro k
    rw [← (hJ i).2.2 k]
    exact auxiliaryContactReferenceTile_mem U s (f i k)
  have hinj (i : I) :
      Set.InjOn (projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) ((J i).tiles : Set _) := by
    rintro e he e' he' h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he')
    let a' : Fin (J i).length := ⟨a, Finset.mem_range.mp ha⟩
    let b' : Fin (J i).length := ⟨b, Finset.mem_range.mp hb⟩
    have heq : a' = b' := (f i).injective ((auxiliaryContactReferenceTile U s).injective
      (((hJ i).2.2 a').trans (h.trans ((hJ i).2.2 b').symm)))
    exact congrArg (fun k : Fin (J i).length => (J i).tile k.val) heq
  have hA : A.Finite := periodicStackEnlargement_finite _ _ _ _
    (auxiliaryMatchingSurface_perfect S₀) T pieces L hR
  refine ⟨hI, J, f, hA.toFinset, fun i => ⟨hJ i, hrows i, hinj i⟩, hA.coe_toFinset, ?_, ?_⟩
  · intro tile ht
    exact hA.mem_toFinset.mpr (subset_periodicStackEnlargement _ _ _ _ T pieces L hR
      (fun i J' h => Sum.inr.inj h ▸ hrows i) ht)
  · intro tile ht
    have hT : (T : Set Tiles) ⊆ projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂ '' φ := by
      rw [auxiliaryReference_tileImage]
      exact auxiliaryLiftFirstGasPatternTiles_subset U s t g
    have hm := periodicStackEnlargement_subset_tiling _ _ _ _ T pieces L R hT (hA.mem_toFinset.mp ht)
    rw [auxiliaryReference_tileImage] at hm
    exact hm

/-- The low-cost contact window is read from the tubes of all actual
long slots. The slot readout fixes the quotient tiles of every chosen row. -/
def AuxiliaryLiftFirstLowCostWindow (t : ℝ) (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (L : ℕ) (R : ℝ) (Q : Finset (U.family.Plaquette (some s))) : Prop :=
  let I := AuxiliaryLiftFirstLongSlots U s t g L
  ∃ (_ : Fintype I) (J : I → StraightRow) (f : ∀ i, Fin (J i).length ↪ ↥Ref),
    (∀ i, AuxiliaryLiftFirstRowReadsSlot U s t g L i (J i) (f i) ∧
      (↑(J i).tiles : Set (HexVertex × HexVertex)) ⊆ φ ∧
      Set.InjOn (projectPeriodicTile (S₀).n (S₀).Θ₁ (S₀).Θ₂) ((J i).tiles : Set _)) ∧
    (↑((Q.subtype (· ∈ Ref)).map (auxiliaryContactReferenceTile U s)) : Set Tiles) =
      periodicStackEnlargement (S₀).n (S₀).Θ₁ (S₀).Θ₂ φ
        (auxiliaryLiftFirstGasPatternTiles U s t g) (fun i => .inr (J i)) L R

private theorem gas_exists_lowCostWindow (t : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    ∃ Q : Finset (U.family.Plaquette (some s)),
      (auxiliaryLiftFirstNormalizedGasData U s t).pattern g ⊆ Q ∧ Q ⊆ Ref ∧
        AuxiliaryLiftFirstLowCostWindow U s t g L R Q := by
  obtain ⟨hI, J, f, W, hJ, hW, hTW, hM⟩ := auxiliaryLiftFirstGas_retainedEnlargement U s t g L hL R hR
  have hQ := (auxiliaryLiftFirstGas_contactWindow_of_tiles U s t g W hM).exists
  obtain ⟨Q, hQ, hcode, hcontain⟩ := hQ
  exact ⟨Q, hcontain.mpr hTW, hQ, hI, J, f, hJ,
    (congrArg (fun W : Finset Tiles => (W : Set Tiles)) hcode).trans hW⟩

/-- The actual enlargement with the source high-cost test. A low-cost
term uses the rows of every long revised slot (Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryLiftFirstGas_exists_enlargedWindow (t β : ℝ)
    (g : (auxiliaryLiftFirstNormalizedGasData U s t).Config)
    (L : ℕ) (hL : 2 ≤ L) (R : ℝ) (hR : 2 ≤ R) :
    let G := auxiliaryLiftFirstNormalizedGasData U s t
    ∃ Q : Finset (U.family.Plaquette (some s)), G.pattern g ⊆ Q ∧ Q ⊆ Ref ∧
      ((G.pattern g).card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g →
        Q = G.pattern g) ∧
      (interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g < (G.pattern g).card →
        AuxiliaryLiftFirstLowCostWindow U s t g L R Q) := by
  intro G
  by_cases h : (G.pattern g).card ≤ interfaceHistoryBudget β * auxiliaryLiftFirstGasCost U s g
  · exact ⟨G.pattern g, Finset.Subset.refl _, auxiliaryLiftFirstNormalizedGas_pattern_subset U s t g,
      fun _ => rfl, fun hn => (not_lt_of_ge h hn).elim⟩
  · obtain ⟨Q, hsub, hQ, hwindow⟩ := gas_exists_lowCostWindow U s t g L hL R hR
    exact ⟨Q, hsub, hQ, fun hc => (h hc).elim, fun _ => hwindow⟩

end
end TiltedIsing.Impl.RG
