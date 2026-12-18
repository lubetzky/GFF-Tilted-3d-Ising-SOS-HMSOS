-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PreparedSiteSlots
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusGrid
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PreparationSpatialMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3IncomingProjection
import Mathlib.Tactic

/-! # Summing receiving sites against the next physical covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The full receiving fibre has exactly the original differentiated
wave times the preparation multiplier. This is a signed sum and keeps
the Fourier phase of the emitted site. -/
theorem physicalT3_preparedSiteSlot_character_sum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ)
    (l : JetLeg × Q[T]) (χ : AddChar Q[T] ℂ) :
    let a := l.1.1
    let u := (infraredLabelFlavor a, χ)
    let D := physicalNativeShellChart A
    (∑ y : Q[T], physicalT3PreparedSiteSlot G A k z l y * finiteVolumeBBFCharge a χ y) =
      physicalT3PreparationMultiplier G A k z (G.grid.symm u) *
        (jetLegMultiplier a l.1.2 (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) u) *
          finiteVolumeBBFCharge a χ l.2) := by
  intro a u D
  let N : ℂ := Fintype.card Q[T]
  let c (η : AddChar Q[T] ℂ) := finiteVolumeBBFCharge a η
  let b (η : AddChar Q[T] ℂ) :=
    let v := (infraredLabelFlavor a, η)
    physicalT3PreparationMultiplier G A k z (G.grid.symm v) *
      jetLegMultiplier a l.1.2 (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) v)
  have hN : N ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hortho (η : AddChar Q[T] ℂ) :
      (∑ y : Q[T], c η (-y) * c χ y) = if η = χ then N else 0 := by
    have h (v w : AddChar Q[T] ℂ) :
        (∑ y : Q[T], v (-y) * w y) = if v = w then N else 0 := by
      have hs : (∑ y : Q[T], v (-y) * w y) = ∑ y : Q[T], (w / v) y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [AddChar.div_apply, AddChar.map_neg_eq_inv, mul_comm]
      rw [hs, AddChar.sum_eq_ite]
      simp [N, show w / v = 0 ↔ v = w by change w / v = 1 ↔ _; rw [div_eq_one, eq_comm]]
    dsimp only [c]
    by_cases hc : a.val % 2 = 0
    · simpa only [finiteVolumeBBFCharge, hc, ite_true] using h η χ
    · simpa only [finiteVolumeBBFCharge, hc, ite_false, inv_inj] using h η⁻¹ χ⁻¹
  calc
    _ = N⁻¹ * ∑ y : Q[T], ∑ η : AddChar Q[T] ℂ,
        (b η * c η l.2) * (c η (-y) * c χ y) := by
      change (∑ y : Q[T], (N⁻¹ * ∑ η, b η * c η (l.2 - y)) * c χ y) = _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro η _
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    _ = N⁻¹ * ∑ η : AddChar Q[T] ℂ, (b η * c η l.2) *
        ∑ y : Q[T], c η (-y) * c χ y := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [hortho]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change N⁻¹ * (b χ * c χ l.2 * N) = _
      rw [mul_comm _ N, ← mul_assoc, inv_mul_cancel₀ hN, one_mul]
      exact mul_assoc _ _ _

/-- In a contraction the receiving-fibre Fourier multiplier is the
single field unit wherever the next regular covariance is nonzero.
This applies to the entries of selected lines and residual blocks. -/
theorem physicalT3_preparationMultiplier_mul_shell
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ) (i : Fin G.modes) :
    physicalT3PreparationMultiplier G A k z i * physicalTorusGridMatrix G A k h i i =
      (if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))) * physicalTorusGridMatrix G A k h i i := by
  let D := physicalNativeShellChart A
  let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid
  by_cases ha : adaptedInfraredCutoff D k (q i) ≠ 0
  · change (if adaptedInfraredCutoff D k (q i) ≠ 0 then
        (if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))) else 0) * _ = _
    rw [ite_eq_left ha]
  · have hzero := physicalT3GridMatrix_supported_on_incomingModes G A k h i (by
      simpa [coefficientRgRetainedCutoffModes, D, q] using ha)
    rw [hzero, mul_zero, mul_zero]

/-- Summing the entire receiving fibre of an inherited slot into the
next regular paired entry leaves the native differentiated wave and one
field-unit factor. The other endpoint and the grid normalization can be
included in `continuation`. Finite Fourier orthogonality works in both
colours and performs the signed sum before taking norms. -/
theorem physicalT3_preparedSiteSlot_sum_mul_shell
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ)
    (l : JetLeg × Q[T]) (continuation : AddChar Q[T] ℂ → ℂ) :
    let a := l.1.1
    let μ (χ : AddChar Q[T] ℂ) := G.grid.symm (infraredLabelFlavor a, χ)
    let C (χ : AddChar Q[T] ℂ) := physicalTorusGridMatrix G A k h (μ χ) (μ χ)
    let wave (χ : AddChar Q[T] ℂ) :=
      jetLegMultiplier a l.1.2 (finiteVolumeBBFGridMomentum Γ[T]
        (G.flavorTwist (physicalNativeShellChart A)) (infraredLabelFlavor a, χ)) *
        finiteVolumeBBFCharge a χ l.2
    (∑ y : Q[T], physicalT3PreparedSiteSlot G A k z l y *
      ∑ χ : AddChar Q[T] ℂ, finiteVolumeBBFCharge a χ y * (C χ * continuation χ)) =
      (if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))) *
        ∑ χ : AddChar Q[T] ℂ, wave χ * (C χ * continuation χ) := by
  intro a μ C wave
  let u : ℂ := if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))
  let K := physicalT3PreparedSiteSlot G A k z l
  calc
    _ = ∑ y : Q[T], ∑ χ : AddChar Q[T] ℂ,
        (K y * finiteVolumeBBFCharge a χ y) * (C χ * continuation χ) := by
      simp only [Finset.mul_sum, mul_assoc, K]
    _ = ∑ χ : AddChar Q[T] ℂ, (∑ y : Q[T], K y * finiteVolumeBBFCharge a χ y) *
        (C χ * continuation χ) := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro χ _
      have hχ := physicalT3_preparedSiteSlot_character_sum G A k z l χ
      change (∑ y : Q[T], K y * finiteVolumeBBFCharge a χ y) =
        physicalT3PreparationMultiplier G A k z (μ χ) * wave χ at hχ
      rw [hχ]
      have hc := physicalT3_preparationMultiplier_mul_shell G A k h z (μ χ)
      change physicalT3PreparationMultiplier G A k z (μ χ) * C χ = u * C χ at hc
      calc
        _ = (physicalT3PreparationMultiplier G A k z (μ χ) * C χ) *
            (wave χ * continuation χ) := by ring
        _ = _ := by rw [hc]; ring

/-- An independent receiving window leaves the complementary receiving
rows in the exact identity. The complementary term is indexed by the
same quotient slots as the full receiving sum. -/
theorem physicalT3_preparedSiteSlot_window_eq_full_sub_compl
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ)
    (h : ConditionalRenormalizedTreesHistoryCoordinates k) (z : ℂ)
    (l : JetLeg × Q[T]) (continuation : AddChar Q[T] ℂ → ℂ)
    (window : Finset Q[T]) :
    let a := l.1.1
    let μ (χ : AddChar Q[T] ℂ) := G.grid.symm (infraredLabelFlavor a, χ)
    let C (χ : AddChar Q[T] ℂ) := physicalTorusGridMatrix G A k h (μ χ) (μ χ)
    let wave (χ : AddChar Q[T] ℂ) :=
      jetLegMultiplier a l.1.2 (finiteVolumeBBFGridMomentum Γ[T]
        (G.flavorTwist (physicalNativeShellChart A)) (infraredLabelFlavor a, χ)) *
        finiteVolumeBBFCharge a χ l.2
    let row (y : Q[T]) := physicalT3PreparedSiteSlot G A k z l y *
      ∑ χ : AddChar Q[T] ℂ, finiteVolumeBBFCharge a χ y * (C χ * continuation χ)
    (∑ y ∈ window, row y) =
      (if k = 0 then 1 else (1 + z)^(-(1/2 : ℂ))) *
        (∑ χ : AddChar Q[T] ℂ, wave χ * (C χ * continuation χ)) - ∑ y ∈ windowᶜ, row y := by
  intro a μ C wave row
  apply eq_sub_of_add_eq
  rw [Finset.sum_add_sum_compl]
  exact physicalT3_preparedSiteSlot_sum_mul_shell G A k h z l continuation

/-- On a product of receiving fibres, grouping an inherited row of the
residual block under the determinant preserves its signed contribution.
Interpolation weights can be included in the row table. This identity
requires independent choices across rows and works for singular blocks. -/
theorem physicalT3_residualDet_sum_receivingRows
    {r : ℕ} {Y : Type*} [Fintype Y]
    (K : Fin r → Y → ℂ) (B : Fin r → Y → Fin r → ℂ) :
    (Matrix.of fun i j => ∑ y, K i y * B i y j).det =
      ∑ y : Fin r → Y, (∏ i, K i (y i)) * (Matrix.of fun i j => B i (y i) j).det := by
  let det := (Matrix.detRowAlternating : (Fin r → ℂ) [⋀^Fin r]→ₗ[ℂ] ℂ).toMultilinearMap
  change det (fun i j => ∑ y, K i y * B i y j) = _
  have h : (fun i j => ∑ y, K i y * B i y j) =
      (fun i => ∑ y, K i y • B i y) := by
    funext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [h, det.map_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [det.map_smul_univ, smul_eq_mul]
  rfl

/-- A nonzero off-diagonal slot rules out a preimage under the inherited
plane branch that uses one site for emission and reception.
The obstruction is invariant under changes of period representative. -/
theorem physicalT3_preparedSiteSlot_no_diagonalPlaneLift_of_active_drop
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (k : ℕ) (z : ℂ) (a : Fin 4)
    (χ η : AddChar Q[T] ℂ)
    (hscale : (if k = 0 then (1 : ℂ) else (1 + z)^(-(1/2 : ℂ))) ≠ 0)
    (hχ : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A))
        (infraredLabelFlavor a, χ)) ≠ 0)
    (hη : adaptedInfraredCutoff (physicalNativeShellChart A) k
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist (physicalNativeShellChart A))
        (infraredLabelFlavor a, η)) = 0) :
    ∃ y : Q[T], physicalT3PreparedSiteSlot G A k z ((a, JetMultiIndex.zero),0) y ≠ 0 ∧
      ¬ ∃ x : ℤ × ℤ, (x : Q[T]) = 0 ∧ (x : Q[T]) = y := by
  obtain ⟨y, hy, hK⟩ :=
    physicalT3_preparedSiteSlot_exists_nonzero_offDiagonal G A k z a χ η hscale hχ hη
  refine ⟨y, hK, ?_⟩
  rintro ⟨x, h₀, hy'⟩
  exact hy (hy'.symm.trans h₀)

end TiltedIsing.Impl.RG.Packet3

