-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePricePressure
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldLongPrincipalFixedActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusPressureCaps

/-! # Pressure and rooted estimates for the kept short endpoints -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal

/-- The thin and active fat contributions to the kept endpoint budget.
Free source edges are absent on this zero-source carrier. -/
@[expose] noncomputable def uvSectionS8ShortPressureActivity
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b β : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) (K p : ℝ) : UVNativeFieldEndpoint d.T → ℝ≥0∞
  | .inl q => ENNReal.ofReal ((K * rgFermionThinRate F β) ^ (2 * rgTorusPatternSize q)) +
      if d.Q.torusFatPart d.T d.hT q = 0 then 0
      else ENNReal.ofReal (Real.exp (-(p / 2) * rgTorusPatternSize q))
  | .inr _ => 0

/-- Spend the determinant gain and residual bound of the selected packing
on the physical short pressure costs. -/
theorem uvSectionS8Short_projectedActivityCap_of_selectedPacking
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b β : ℝ}
    {P : VacuumPacketOneMember W support s b}
    (d : UVSectionS8PhysicalDatum F P β) {η M p δ : ℝ}
    (hη : 0 < η) (hp : p ≤ freeDimerPressure d.i.val)
    (hy₀ : d.G.twist 0 = 1) (hy₁ : ‖d.G.twist 1‖ = 1) (hy₂ : ‖d.G.twist 2‖ = 1)
    (hPack : ∀ (R : RGPlanarPattern)
      (hi : Set.InjOn (quotientHex (rgPeriodLattice d.T.basis))
        (rgPlanarPatternSupportFinset R : Set HexVertex)),
      UVSectionKeep F d.T 0 (.inl R) →
      d.Q.torusFatPart d.T d.hT (torusFirstTrees_projectPlanarPattern d.T R hi) ≠ 0 →
      let patch := vacuumPlanarInputPatch P.packingSize (P.packing d.i) true (.inl R)
      (Fintype.card patch.2.2.Residual : ℝ) ≤ δ * rgPlanarPatternSize R ∧
        Real.exp ((freeDimerPressure d.i.val - δ) * rgPlanarPatternSize R) ≤
          ‖(selectedPatchMatrix patch.2.2 d.i.val).det‖) :
    let H := 1 + (8 * (1 + Real.sqrt M) / η) * (3 * Real.sqrt M)
    5 * η + 2 * F.epsilon β + δ * (1 + Real.log H) ≤ p / 2 →
    UVSectionS8ShortProjectedActivityCap d η M
      (uvSectionS8ShortPressureActivity d (Real.exp (5 * η) * H) p) := by
  intro H hmargin
  apply uvSectionS8Short_projectedActivityCap_of_planarPressure d _ hy₀ hy₁ hy₂
  intro x R hi hx hk patch det coeff
  cases x with
  | inr e => cases hx
  | inl q =>
    have hq : torusFirstTrees_projectPlanarPattern d.T R hi = q := (Sum.inl.inj hx).symm
    let n := rgPlanarPatternSize R
    have hn : rgTorusPatternSize q = n :=
      (congrArg rgTorusPatternSize hq).symm.trans
        (torusFirstStep_projectPlanarPattern_size d.T R hi)
    have hpatch (tag : Bool) : (patch tag).1 = n :=
      firstTreeCanonicalInputData_size P.packingSize (P.packing d.i) (R, tag)
    have hunit : det false = 1 := by
      change ‖(selectedPatchMatrix (firstTreeCanonicalInputData P.packingSize
        (P.packing d.i) (R, false)).2.2 d.i.val).det‖ = 1
      rw [firstTreeCanonicalInputData_thin_matrix, Matrix.det_one, norm_one]
    have hy (j : Fin 3) : ‖d.G.twist j‖ = 1 := by
      fin_cases j
      · simp [hy₀]
      · exact hy₁
      · exact hy₂
    obtain ⟨Q', hcoeff⟩ := rgTorusLabelledCoefficient_bounds F β d.hβ d.ξ d.hξ
    have hThin : d.Q.torusThinPart d.T d.hT q = Q'.torusThinPart d.T d.hT q := by
      rw [d.Q.torus_thin_part_definition d.T d.hT q, Q'.torus_thin_part_definition d.T d.hT q]
    have hFat : d.Q.torusFatPart d.T d.hT q = Q'.torusFatPart d.T d.hT q := by
      rw [d.Q.torus_fat_part_definition d.T d.hT q, Q'.torus_fat_part_definition d.T d.hT q]
    let part tag := ENNReal.ofReal (coeff tag / det tag *
      (Real.exp (5 * η * (patch tag).1) * H ^ Fintype.card (patch tag).2.2.Residual))
    have hcost (tag : Bool) : part tag = vacuumTorusReservedEndpointCost
        (9 * η / 2) (η / 2) M n (Fintype.card (patch tag).2.2.Residual) (coeff tag) (det tag) := by
      unfold part vacuumTorusReservedEndpointCost H
      rw [show 5 * η * ((patch tag).1 : ℝ) = 5 * η * (n : ℝ) by rw [hpatch],
        show 5 * η * (n : ℝ) = (9 * η / 2) * n + (η / 2) * n by ring,
        Real.exp_add, show 4 * (1 + Real.sqrt M) / (η / 2) = 8 * (1 + Real.sqrt M) / η by ring]
      congr 1
      ring
    have hthin : part false ≤ ENNReal.ofReal
        (((Real.exp (5 * η) * H) * rgFermionThinRate F β) ^ (2 * n)) := by
      have hc : coeff false ≤ rgFermionThinRate F β ^ (2 * n) := by
        simp only [coeff, vacuumTorusEndpointSplitMass, Bool.false_eq_true, ite_false,
          rgTorusLabelledThinCoefficient, hThin]
        have h := (hcoeff d.T d.hT d.i.val d.G.twist hy q).1
        rw [rgTorusPatternSupport_card, hn] at h
        exact h
      have hb : Fintype.card (patch false).2.2.Residual ≤ n :=
        (Fintype.card_subtype_le _).trans_eq ((Fintype.card_fin _).trans (hpatch false))
      rw [hcost, hunit]
      have h := vacuumTorusReservedEndpointCost_thin_le (t := 9 * η / 2) (M := M)
        (by positivity : 0 < η / 2) (by positivity) (Real.exp_nonneg _) hb hc
      dsimp only at h
      rw [show 9 * η / 2 + η / 2 = 5 * η by ring,
        show 4 * (1 + Real.sqrt M) / (η / 2) = 8 * (1 + Real.sqrt M) / η by ring] at h
      exact h
    change (∀ tag, coeff tag ≠ 0 → det tag ≠ 0) ∧
      (∑ tag, part tag) ≤ uvSectionS8ShortPressureActivity d (Real.exp (5 * η) * H) p (.inl q)
    rw [Fintype.sum_bool, add_comm, uvSectionS8ShortPressureActivity, hn]
    by_cases hf : d.Q.torusFatPart d.T d.hT q = 0
    · have hz : coeff true = 0 := by
        simp [coeff, vacuumTorusEndpointSplitMass, rgTorusLabelledFatCoefficient, hf]
      refine ⟨?_, add_le_add hthin ?_⟩
      · intro tag ht
        cases tag
        · rw [hunit]
          exact one_ne_zero
        · exact (ht hz).elim
      · simp [part, hz, hf]
    · have hqfat := hPack R hi hk (hq ▸ hf)
      have hgain : Real.exp ((p - δ) * n) ≤ det true :=
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
          (sub_le_sub_right hp δ) (Nat.cast_nonneg _))).trans hqfat.2
      have hc : coeff true ≤ Real.exp (2 * F.epsilon β * n) := by
        simp only [coeff, vacuumTorusEndpointSplitMass, ite_true, rgTorusLabelledFatCoefficient, hFat]
        have h := (hcoeff d.T d.hT d.i.val d.G.twist hy q).2
        rw [rgTorusPatternSupport_card, hn, Nat.cast_mul, Nat.cast_ofNat] at h
        exact h.trans_eq (by ring_nf)
      have hc₀ : 0 ≤ coeff true := norm_nonneg _
      have hfat : part true ≤ ENNReal.ofReal (Real.exp (-(p / 2) * n)) := by
        rw [hcost]
        apply vacuumTorusReservedEndpointCost_fat_le (by positivity : 0 < η / 2) hc₀ hc hgain hqfat.1
        rw [show 4 * (1 + Real.sqrt M) / (η / 2) = 8 * (1 + Real.sqrt M) / η by ring]
        change 9 * η / 2 + η / 2 + 2 * F.epsilon β + δ * (1 + Real.log H) ≤ p / 2
        linarith only [hmargin]
      refine ⟨?_, add_le_add hthin (by simpa only [if_neg hf] using hfat)⟩
      intro tag _
      cases tag
      · rw [hunit]
        exact one_ne_zero
      · exact ne_of_gt ((Real.exp_pos _).trans_le hgain)

end TiltedIsing.Impl.RG.Packet3
