-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PhysicalWordReadout
import Mathlib.Tactic

/-! # Forward transport of an emitted slot in the quotient site basis -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

private theorem chargedCharacter_orthogonality {T : RGTorusShape}
    (α : Fin 4) (η χ : AddChar Q[T] ℂ) :
    (∑ y : Q[T], finiteVolumeBBFCharge α η (-y) * finiteVolumeBBFCharge α χ y) =
      if η = χ then (Fintype.card Q[T] : ℂ) else 0 := by
  have h (a b : AddChar Q[T] ℂ) : (∑ y : Q[T], a (-y) * b y) =
      if a = b then (Fintype.card Q[T] : ℂ) else 0 := by
    calc
      _ = ∑ y : Q[T], (b / a) y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [AddChar.div_apply, AddChar.map_neg_eq_inv, mul_comm]
      _ = _ := by
        rw [AddChar.sum_eq_ite]
        simp [show b / a = 0 ↔ a = b by change b / a = 1 ↔ a = b; rw [div_eq_one, eq_comm]]
  rw [h]
  by_cases hc : α.val % 2 = 0 <;> simp [finiteVolumeBBFCharge, hc]

/-- The scalar of one Fourier mode in the physical preparation.
The cutoff is the indicator of its nonzero set. -/
@[expose] noncomputable def physicalT3PreparationMultiplier {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (i : Fin G.modes) : ℂ :=
  let D := physicalNativeShellChart A
  let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) (G.grid i)
  if adaptedInfraredCutoff D k q ≠ 0 then
    if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
  else 0

private theorem preparation_gridField {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (α : Fin 4) (χ : AddChar Q[T] ℂ) :
    let D := physicalNativeShellChart A
    let v := finiteVolumeBBFGridField Γ[T] G.grid α χ
    physicalT3PreparationFieldMap G k z (G.projection D k v) =
      physicalT3PreparationMultiplier G A k z (G.grid.symm (infraredLabelFlavor α, χ)) • v := by
  intro D v
  let i := G.grid.symm (infraredLabelFlavor α, χ)
  have hmem : i ∈ coefficientRgRetainedCutoffModes D k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid) ↔
      adaptedInfraredCutoff D k (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) (G.grid i)) ≠ 0 := by
    simp [coefficientRgRetainedCutoffModes]
  change physicalT3PreparationFieldMap G k z (G.projection D k v) =
    physicalT3PreparationMultiplier G A k z i • v
  rw [show physicalT3PreparationMultiplier G A k z i =
      if adaptedInfraredCutoff D k (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) (G.grid i)) ≠ 0
        then if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ)) else 0 from rfl]
  simp only [← hmem]
  let S := coefficientRgRetainedCutoffModes D k
    (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
  change physicalT3PreparationFieldMap G k z (finiteVolumeActiveModeProjection S v) =
    (if i ∈ S then if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ)) else 0) • v
  have hv : v = if α.val % 2 = 0 then (Fintype.card Q[T] : ℂ)⁻¹ • blackVector i
      else whiteVector i := rfl
  by_cases hc : α.val % 2 = 0 <;>
    by_cases ha : i ∈ S <;>
    by_cases hk : k = 0 <;>
    simp [hv, ha, hc, hk, physicalT3PreparationFieldMap,
      diracScalarGeneratorMap, smul_smul, mul_comm]

/-- The site matrix element of the physical projector and the single
field conversion. The derivative stays in the emitted slot's symbol.
The receiving slot `y` is undifferentiated and uses the same periodic gauge. -/
@[expose] noncomputable def physicalT3PreparedSiteSlot {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (l : JetLeg × Q[T]) (y : Q[T]) : ℂ :=
  let D := physicalNativeShellChart A
  let τ := G.flavorTwist D
  let α := l.1.1
  (Fintype.card Q[T] : ℂ)⁻¹ * ∑ χ : AddChar Q[T] ℂ,
    (physicalT3PreparationMultiplier G A k z (G.grid.symm (infraredLabelFlavor α, χ)) *
      jetLegMultiplier α l.1.2 (finiteVolumeBBFGridMomentum Γ[T] τ (infraredLabelFlavor α, χ))) *
      finiteVolumeBBFCharge α χ (l.2 - y)

/-- A single inherited occurrence is transported forward to the upper
site slots. This generator identity precedes selection of fast or
retained slots and uses the same phase for either kind of occurrence. -/
theorem physicalT3PreparedSiteSlot_sum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (l : JetLeg × Q[T]) :
    physicalT3PreparationFieldMap G k z
        (G.projection (physicalNativeShellChart A) k (physicalT3SiteGenerator G A l)) =
      ∑ y : Q[T], physicalT3PreparedSiteSlot G A k z l y •
        physicalT3SiteGenerator G A ((l.1.1, JetMultiIndex.zero), y) := by
  let τ := G.flavorTwist (physicalNativeShellChart A)
  let α := l.1.1
  let N : ℂ := Fintype.card Q[T]
  let c (χ : AddChar Q[T] ℂ) := finiteVolumeBBFCharge α χ
  let v (χ : AddChar Q[T] ℂ) := finiteVolumeBBFGridField Γ[T] G.grid α χ
  let b (χ : AddChar Q[T] ℂ) := physicalT3PreparationMultiplier G A k z
    (G.grid.symm (infraredLabelFlavor α, χ)) *
      jetLegMultiplier α l.1.2 (finiteVolumeBBFGridMomentum Γ[T] τ (infraredLabelFlavor α, χ))
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hslot (χ : AddChar Q[T] ℂ) :
      (∑ y : Q[T], (N⁻¹ * ∑ η : AddChar Q[T] ℂ, b η * c η (l.2 - y)) * c χ y) =
        b χ * c χ l.2 := by
    calc
      _ = N⁻¹ * ∑ y : Q[T], ∑ η : AddChar Q[T] ℂ,
        (b η * c η l.2) * (c η (-y) * c χ y) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro η _
        rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
        ring
      _ = N⁻¹ * ∑ η : AddChar Q[T] ℂ, (b η * c η l.2) *
          ∑ y : Q[T], c η (-y) * c χ y := by
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      _ = _ := by
        simp_rw [show ∀ η, (∑ y : Q[T], c η (-y) * c χ y) = if η = χ then N else 0 from
          fun η => chargedCharacter_orthogonality α η χ]
        simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        field_simp
  have hfield (y : Q[T]) : physicalT3SiteGenerator G A ((α, JetMultiIndex.zero), y) =
      ∑ χ : AddChar Q[T] ℂ, c χ y • v χ := by
    simp [physicalT3SiteGenerator, finiteVolumeBBFSiteField, jetLegMultiplier_zero, c, v]
  have hread : physicalT3PreparationFieldMap G k z
      (G.projection (physicalNativeShellChart A) k (physicalT3SiteGenerator G A l)) =
        ∑ χ : AddChar Q[T] ℂ, (b χ * c χ l.2) • v χ := by
    unfold physicalT3SiteGenerator finiteVolumeBBFSiteField
    simp only [map_sum, map_smul, preparation_gridField, smul_smul]
    apply Finset.sum_congr rfl
    intro χ _
    rw [show (jetLegMultiplier α l.1.2
        (finiteVolumeBBFGridMomentum Γ[T] τ (infraredLabelFlavor α, χ)) * c χ l.2) *
        physicalT3PreparationMultiplier G A k z (G.grid.symm (infraredLabelFlavor α, χ)) =
        b χ * c χ l.2 by unfold b; ring]
  calc
    _ = ∑ χ : AddChar Q[T] ℂ, (b χ * c χ l.2) • v χ := hread
    _ = ∑ χ : AddChar Q[T] ℂ,
        (∑ y : Q[T], (N⁻¹ * ∑ η : AddChar Q[T] ℂ, b η * c η (l.2 - y)) * c χ y) • v χ := by
      simp_rw [hslot]
    _ = _ := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      change _ = physicalT3PreparedSiteSlot G A k z l y • physicalT3SiteGenerator G A
        ((α, JetMultiIndex.zero), y)
      rw [hfield, Finset.smul_sum]
      simp only [smul_smul]
      rfl

/-- Every receiving position remains attached to its ordered emitted
slot. Exterior evaluation distributes the quotient transport over the
Cartesian product of those positions, including any coincidences. -/
theorem physicalT3PreparedWordReadout_eq_siteSlotSum {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (I : Finset (Fin (2 * G.modes))) {d : ℕ}
    (l : Fin d → JetLeg × Q[T]) :
    physicalT3PreparedWordReadout G A k z I (physicalT3SiteGenerator G A ∘ l) =
      ∑ y : Fin d → Q[T], (∏ i, physicalT3PreparedSiteSlot G A k z (l i) (y i)) *
        (monomialBasis G.modes).coord I (ExteriorAlgebra.ιMulti ℂ d
          (fun i => physicalT3SiteGenerator G A (((l i).1.1, JetMultiIndex.zero), y i))) := by
  let W := (ExteriorAlgebra.ιMulti ℂ d (M := GeneratorSpace G.modes)).toMultilinearMap
  unfold physicalT3PreparedWordReadout
  simp only [Function.comp_def, physicalT3PreparedSiteSlot_sum]
  change (monomialBasis G.modes).coord I (W (fun i => ∑ y : Q[T],
    physicalT3PreparedSiteSlot G A k z (l i) y •
      physicalT3SiteGenerator G A (((l i).1.1, JetMultiIndex.zero), y))) = _
  rw [W.map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [W.map_smul_univ, map_smul, smul_eq_mul]
  rfl

end TiltedIsing.Impl.RG.Packet3

