-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceFreshCovarianceColumns

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffFibre

/-! # Group the tested cutoff rows by their Wick colour -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

/-- The discrete choices preceding the placements of a covariance column. -/
abbrev Packet9CovarianceColourIndex (m : ℕ) :=
  Σ r : ℕ, Σ owner : Fin (m + 1) → Fin (r + 2), Σ c : Fin (r + 2) → Item5InputComponent,
    Σ d : JetKernelOneStepColorDatum (r + 2), Σ π : Equiv.Perm (Fin d.external), ChannelIx d.family

/-- The original placement, mark, and cutoff requests of a fixed colour. -/
abbrev Packet9CovarianceColourFibre {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length) :
    Packet9CovarianceColourIndex m → Type
  | ⟨r, owner, c, d, π, h⟩ =>
    Σ z : (∀ i, Item5ChildAllocation (L := JetLeg) d.family (pivot r d) owner i),
      CovariancePlacementColumn X Y j d (pivot r d) π owner h c z

/-- Separate the fixed colour from its cutoff placement data. -/
@[expose] def packet9CovarianceColourFibreEquiv {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length) :
    CovarianceGroupedColumn X Y j m pivot ≃
      (Σ c : Packet9CovarianceColourIndex m, Packet9CovarianceColourFibre X Y j pivot c) where
  toFun := fun ⟨r, d, π, owner, h, c, v⟩ => ⟨⟨r, owner, c, d, π, h⟩, v⟩
  invFun := fun ⟨⟨r, owner, c, d, π, h⟩, v⟩ => ⟨r, d, π, owner, h, c, v⟩
  left_inv := by rintro ⟨r, d, π, owner, h, c, v⟩; rfl
  right_inv := by rintro ⟨⟨r, owner, c, d, π, h⟩, v⟩; rfl

/-- The tested mass of the original cutoff rows in one colour fibre. -/
@[expose] noncomputable def packet9CovarianceColourFibreMass
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (F : Item5Cutoff) (κ b τ s t : ℝ) (c : Packet9CovarianceColourIndex m) : ENNReal :=
  let W := X.sourceWickAddresses Y j false
  let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y j false m)
    F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
  let E := covarianceGroupedEquiv X Y j m pivot
  let L := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
  let g := packet9CovarianceColourFibreEquiv (m := m) X Y j pivot
  ∑' (v : Packet9CovarianceColourFibre X Y j pivot c) (u : Pt),
    let a := (L (E (g.symm ⟨c, v⟩)).val).original
    R u a * packet9RelativeSourceTest A u a.1

/-- Apply the original column cover and then sum bounds over the same
colour fibres, retaining the profile tests on every restored row. -/
theorem packet9_testedFreshCovarianceRows_le_colourFibres
    {D : KernelChart} {m : ℕ} (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    (F : Item5Cutoff) (κ b τ s t : ℝ) (B : Packet9CovarianceColourIndex m → ENNReal) :
    let W := X.sourceWickAddresses Y j false
    let R := item5RelativeOccurrenceRow W (D.item5PositiveAddressTransport.wick X Y j false m)
      F (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s t
    let E := covarianceGroupedEquiv X Y j m pivot
    let L := Item5RootedCutoffColumn.placedEquiv X Y j m pivot
    let g := packet9CovarianceColourFibreEquiv (m := m) X Y j pivot
    (∀ c, packet9CovarianceColourFibreMass X Y j A pivot F κ b τ s t c ≤ B c) →
    (∑' (u : Pt) (a : Σ p : Item5RelativeSourceSlot m, (W (p.atAnchor 0)).Ix),
      if X.sourceWickMarkKind Y j false (a.1.atAnchor 0) a.2 = .child then 0
      else R u a * packet9RelativeSourceTest A u a.1) ≤
    ∑' c, B c := by
  intro W R E L g hB
  refine (packet9_testedFreshCovarianceRows_le_grouped X Y j A pivot F κ b τ s t).trans ?_
  let raw (v : CovarianceGroupedColumn X Y j m pivot) (u : Pt) :=
    let a := (L (E v).val).original
    R u a * packet9RelativeSourceTest A u a.1
  change (∑' v, ∑' u, raw v u) ≤ _
  rw [← g.symm.tsum_eq (fun v => ∑' u, raw v u), ENNReal.tsum_sigma']
  exact ENNReal.tsum_le_tsum hB

end TiltedIsing.Impl.RG.Weak51
end
