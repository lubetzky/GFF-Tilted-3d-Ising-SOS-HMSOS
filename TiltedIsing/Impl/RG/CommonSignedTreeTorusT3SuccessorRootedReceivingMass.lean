-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVOutgoingSplit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import Mathlib.Tactic

/-! # Spatial mass test for a retained UV leg -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The physical white receiving entry is the normalized inverse Fourier
transform of the reciprocal jet factor restricted by both hard masks. -/
theorem physicalT3_uvWhiteReceivingCoefficient_eq_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (q : X[T]) (w : Fin 2) (x : Q[T]) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let i (χ : AddChar Q[T] ℂ) := G.grid.symm (w, χ)
    let μ (χ : AddChar Q[T] ℂ) :=
      if i χ ∈ keep O ∧ i χ ∈ keep A then (physicalTorusUVJetFactor G S O 0 (i χ))⁻¹ else 0
    physicalT3UVReceivingCoefficient G S O 0 0 q (jetWhiteLabel w) x =
      (Fintype.card Q[T] : ℂ)⁻¹ *
        ∑ χ, μ χ * χ (x - torusFirstStepModeQuotientEquiv T q) := by
  intro A keep i μ
  let invJet (j : Fin G.modes) := (physicalTorusUVJetFactor G S O 0 j)⁻¹
  let R := physicalTorusFieldDiagonalScaling invJet
  let z := torusFirstStepModeQuotientEquiv T q
  let l := jetWhiteLabel
  let e (v : Fin 2) (χ : AddChar Q[T] ℂ) := G.grid.symm (v, χ)
  let multiplier (v : Fin 2) (χ : AddChar Q[T] ℂ) :=
    if e v χ ∈ keep O ∧ e v χ ∈ keep A then invJet (e v χ) else 0
  have hlabel (v : Fin 2) : infraredLabelFlavor (l v) = v := by
    apply Fin.ext
    change (2*v.val+1) / 2 = v.val
    omega
  have hcolour (v : Fin 2) : (l v).val % 2 ≠ 0 := by
    fin_cases v <;> decide
  have hsite (v : Fin 2) :
      physicalT3SiteGenerator G (movingNativeChart O) ((l v, JetMultiIndex.zero), z) =
        ∑ χ : AddChar Q[T] ℂ, (χ z)⁻¹ • whiteVector (e v χ) := by
    simp [physicalT3SiteGenerator, finiteVolumeBBFSiteField, jetLegMultiplier_zero,
      finiteVolumeBBFGridField, hlabel, hcolour, finiteVolumeBBFCharge, e, AddChar.inv_apply, AddChar.map_neg_eq_inv]
  have hdiag (v : Fin 2) (χ : AddChar Q[T] ℂ) :
      G.projection A 0 (R (G.projection O 0 (whiteVector (e v χ)))) =
        multiplier v χ • whiteVector (e v χ) := by
    change finiteVolumeActiveModeProjection (keep A)
      (R (finiteVolumeActiveModeProjection (keep O) (whiteVector (e v χ)))) = _
    by_cases hO : e v χ ∈ keep O <;> by_cases hA : e v χ ∈ keep A <;>
      simp [hO, hA, R, multiplier, physicalTorusFieldDiagonalScaling_white]
  have hread (v : Fin 2) (χ : AddChar Q[T] ℂ) :
      physicalT3AssignedSiteReadout G (whiteVector (e v χ)) (l w) x =
        if v = w then (Fintype.card Q[T] : ℂ)⁻¹ * χ x else 0 := by
    simp only [physicalT3AssignedSiteReadout, whiteVector, ← colorSumEquiv_inr, Pi.single_apply]
    rw [Finset.sum_eq_single (colorSumEquiv G.modes (Sum.inr (e v χ)))]
    · simp [physicalT3AssignedSlotLabel, physicalT3AssignedSlotSiteCoefficient, e, l, jetWhiteLabel,
        finiteVolumeBBFCharge, AddChar.inv_apply, AddChar.map_neg_eq_inv, Fin.ext_iff]
    · intro a _ ha
      simp [ha]
    · simp
  change physicalT3AssignedSiteReadout G (G.projection A 0 (R (G.projection O 0
    (∑ v, physicalT3SiteGenerator G (movingNativeChart O) ((l v, JetMultiIndex.zero), z))))) (l w) x = _
  simp only [hsite, map_sum, map_smul, hdiag, smul_smul]
  simp_rw [show ∀ f : Fin 2 → GeneratorSpace G.modes,
      physicalT3AssignedSiteReadout G (∑ v, f v) (l w) x =
        ∑ v, physicalT3AssignedSiteReadout G (f v) (l w) x by
    intro f
    simpa only [one_smul, one_mul] using
      physicalT3AssignedSiteReadout_sum_smul G Finset.univ (fun _ : Fin 2 => 1) f (l w) x]
  simp_rw [physicalT3AssignedSiteReadout_sum_smul, hread, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
  change (χ z)⁻¹ * multiplier w χ * ((Fintype.card Q[T] : ℂ)⁻¹ * χ x) = _
  have hm : multiplier w χ = μ χ := rfl
  rw [hm]
  ring

/-- A jump between two sampled characters forces a lower bound on the
weighted absolute mass of the original receiving entry. The weight may
be a first spatial moment, or a spatial reserve dominating that moment. -/
theorem physicalT3_uvWhiteReceiving_weightedMass_ge_of_maskJump
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (q : X[T]) (w : Fin 2)
    (χ ψ : AddChar Q[T] ℂ) (W : Q[T] → ℝ) (ε : ℝ)
    (hsep : ∀ y, ‖χ (-y) - ψ (-y)‖ ≤ ε * W y) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let i (η : AddChar Q[T] ℂ) := G.grid.symm (w, η)
    i χ ∈ keep O ∧ i χ ∈ keep A →
    ¬ (i ψ ∈ keep O ∧ i ψ ∈ keep A) →
    ‖physicalTorusUVJetFactor G S O 0 (i χ) - 1‖ ≤ 1/2 →
    (2/3 : ℝ) ≤ ε * ∑ y, W y * ‖physicalT3UVReceivingCoefficient G S O 0 0 q
      (jetWhiteLabel w) (y + torusFirstStepModeQuotientEquiv T q)‖ := by
  intro A keep i hχ hψ hd
  let z := torusFirstStepModeQuotientEquiv T q
  let E (y : Q[T]) :=
    physicalT3UVReceivingCoefficient G S O 0 0 q (jetWhiteLabel w) (y + z)
  let d := physicalTorusUVJetFactor G S O 0 (i χ)
  let μ (η : AddChar Q[T] ℂ) :=
    if i η ∈ keep O ∧ i η ∈ keep A then (physicalTorusUVJetFactor G S O 0 (i η))⁻¹ else 0
  have hE (y : Q[T]) : E y = (Fintype.card Q[T] : ℂ)⁻¹ * ∑ η, μ η * η y := by
    simpa only [add_sub_cancel_right, E, z] using
      physicalT3_uvWhiteReceivingCoefficient_eq_fourier G S O q w (y + z)
  have hcard : (Fintype.card Q[T] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have horth (a b : AddChar Q[T] ℂ) :
      (∑ y : Q[T], a y * b (-y)) = if a = b then (Fintype.card Q[T] : ℂ) else 0 := by
    calc
      _ = ∑ y : Q[T], (a / b) y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [AddChar.div_apply, AddChar.map_neg_eq_inv]
      _ = _ := by
        rw [AddChar.sum_eq_ite]
        simp [show a / b = 0 ↔ a = b by change a / b = 1 ↔ a = b; rw [div_eq_one]]
  have htransform (b : AddChar Q[T] ℂ) : ∑ y, E y * b (-y) = μ b := by
    simp_rw [hE, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [mul_assoc, ← Finset.mul_sum, horth, mul_ite, mul_zero]
    simp
    field_simp
  have hdiff : (∑ y, E y * (χ (-y) - ψ (-y))) = d⁻¹ := by
    simp only [mul_sub, Finset.sum_sub_distrib, htransform, μ, d, ite_eq_left hχ,
      ite_eq_right hψ, sub_zero]
  have hdle : ‖d‖ ≤ 3/2 := by
    have he : d = (d-1)+1 := by ring
    calc
      ‖d‖ = ‖(d-1)+1‖ := congrArg norm he
      _ ≤ ‖d-1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 3/2 := by rw [norm_one]; linarith
  have hd₀ : d ≠ 0 := by
    intro h
    change ‖d-1‖ ≤ 1/2 at hd
    simp [h] at hd
    norm_num at hd
  calc
    (2/3 : ℝ) ≤ ‖d⁻¹‖ := by
      rw [norm_inv]
      exact (show (2/3 : ℝ) = (3/2 : ℝ)⁻¹ by norm_num).le.trans
        (inv_anti₀ (norm_pos_iff.mpr hd₀) hdle)
    _ = ‖∑ y, E y * (χ (-y) - ψ (-y))‖ := congrArg norm hdiff.symm
    _ ≤ ∑ y, ‖E y * (χ (-y) - ψ (-y))‖ := norm_sum_le _ _
    _ ≤ ε * ∑ y, W y * ‖E y‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro y _
      rw [norm_mul, ← mul_assoc, mul_comm (ε * W y)]
      exact mul_le_mul_of_nonneg_left (hsep y) (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3

