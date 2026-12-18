-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCovarianceRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionResolventRows
import Mathlib.Tactic

/-! # Row sums of the receiving coefficient of the native section

The product `C Jᵀ` of the section covariance and the onsite compensator has row and column sums
at most `q = 2 #JetMultiIndex (c₁ / s) (κ₀ + s κ₁)`: the derivative coefficients of the
compensator meet a column of `C` with a derivative label, which carries a factor `s`. Hence every
row of the receiving coefficient has `ℓ¹` norm at most `(1 + c_col b_J) (1 - q)⁻¹`, uniformly in
the volume. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- Row sums of a product against a weight on the columns of the right factor. -/
theorem uvProd_rowSum_le_weighted {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) (g : ι → ℝ)
    (hN : ∀ w, ∑ v, ‖N w v‖ ≤ g w) (u : ι) :
    ∑ v, ‖(M * N) u v‖ ≤ ∑ w, ‖M u w‖ * g w := by
  calc ∑ v, ‖(M * N) u v‖ ≤ ∑ v, ∑ w, ‖M u w‖ * ‖N w v‖ := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [Matrix.mul_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => (norm_mul _ _).le)
    _ = ∑ w, ‖M u w‖ * ∑ v, ‖N w v‖ := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ w, ‖M u w‖ * g w :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hN w) (norm_nonneg _)

/-- The weighted row sum of a sum of matrix units. -/
theorem uvSingleSum_weightedRow_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (r c : κ → ι) (k : κ → ℂ) (g : ι → ℝ) (hg : ∀ w, 0 ≤ g w) (v : ι) :
    ∑ w, ‖(∑ t, Matrix.single (r t) (c t) (k t)) v w‖ * g w ≤
      ∑ t, if r t = v then ‖k t‖ * g (c t) else 0 := by
  calc ∑ w, ‖(∑ t, Matrix.single (r t) (c t) (k t)) v w‖ * g w
      ≤ ∑ w, ∑ t, ‖Matrix.single (r t) (c t) (k t) v w‖ * g w := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hg w)
        rw [Matrix.sum_apply]
        exact norm_sum_le _ _
    _ = ∑ t, ∑ w, ‖Matrix.single (r t) (c t) (k t) v w‖ * g w := Finset.sum_comm
    _ = ∑ t, if r t = v then ‖k t‖ * g (c t) else 0 := by
        refine Finset.sum_congr rfl fun t _ => ?_
        by_cases h : r t = v
        · have hn (w : ι) : ‖(if c t = w then k t else 0)‖ * g w =
              if c t = w then ‖k t‖ * g w else 0 := by split_ifs <;> simp
          simp [Matrix.single_apply, h, hn]
        · simp [Matrix.single_apply, h]

/-- The black source slot of a compensator unit. -/
@[expose] def uvCompR {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (t : Fin 2 × Option (Fin 2) × Q[T]) : Fin m :=
  ix.symm ((jetBlackLabel t.1, JetMultiIndex.zero), t.2.2)

/-- The white target slot of a compensator unit. -/
@[expose] def uvCompC {T : RGTorusShape} {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (t : Fin 2 × Option (Fin 2) × Q[T]) : Fin m :=
  ix.symm ((jetWhiteLabel t.1, t.2.1.elim JetMultiIndex.zero JetMultiIndex.unit), t.2.2)

theorem uvFieldNativeSectionCompensator_eq_sum_single {T : RGTorusShape} {m : ℕ}
    (P : PhysicalDispersionSetup) (ix : Fin m ≃ JetLeg × Q[T]) :
    uvFieldNativeSectionCompensator P ix = ∑ t : Fin 2 × Option (Fin 2) × Q[T],
      Matrix.single (uvCompR ix t) (uvCompC ix t)
        (lastMode_compensatingJetCoefficient P t.1 t.2.1) := by
  simp only [uvFieldNativeSectionCompensator, Fintype.sum_prod_type, uvCompR, uvCompC]

private theorem uvFlavorCard (w : Fin 2) :
    (Finset.univ.filter fun ℓ : Fin 4 => infraredLabelFlavor ℓ = w).card = 2 := by
  fin_cases w <;> decide

private theorem uvFlavor_sum_ite (w : Fin 2) (A : ℝ) :
    ∑ ℓ : Fin 4, ∑ _α : JetMultiIndex, (if infraredLabelFlavor ℓ = w then A else 0) =
      2 * (Fintype.card JetMultiIndex * A) := by
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hc : (∑ ℓ' : Fin 4, if infraredLabelFlavor ℓ' = w then A else 0) = 2 * A := by
    rw [← Finset.sum_filter, Finset.sum_const, uvFlavorCard, nsmul_eq_mul]
    norm_num
  rw [hc]
  ring

private theorem uvFlavor_white (w : Fin 2) : infraredLabelFlavor (jetWhiteLabel w) = w := by
  fin_cases w <;> decide

private theorem uvJetOrder_zero : JetMultiIndex.zero.order = 0 := by
  simp [JetMultiIndex.order, JetMultiIndex.zero]

private theorem uvJetOrder_unit (a : Fin 2) : (JetMultiIndex.unit a).order = 1 := by
  fin_cases a <;> simp [JetMultiIndex.order, JetMultiIndex.unit, Fin.sum_univ_two]

/-- A row term of the site pairing carries the exact derivative orders. -/
theorem uvSectionSitePairing_rowTerm
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (ℓ ℓ' : Fin 4) (α β : JetMultiIndex) (x : Q[T]) :
    ∑ y : Q[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] ((ℓ, α), x)) (finiteVolumeBBFSiteLeg Γ[T] ((ℓ', β), y))‖ ≤
      if infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ then
        c₁ * s ^ (α.order + β.order) / s else 0 := by
  by_cases hfl : infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ
  · rw [if_pos hfl]
    obtain ⟨hn, hb⟩ := uvSectionPlaneLine_l1_le H (infraredLabelFlavor ℓ) α β
    simp only [finiteVolumeBBFSiteLeg, hfl]
    exact (uvSectionPairing_rowSum_le G S O hR hC (infraredLabelFlavor ℓ) α β hn x).trans hb
  · rw [if_neg hfl]
    have hne : ¬ (infraredLabelFlavor ℓ = infraredLabelFlavor ℓ') := fun h => hfl h.symm
    simp [finiteVolumeBBFGridPairing, finiteVolumeBBFSiteLeg, hne]

/-- A column term of the site pairing carries the exact derivative orders. -/
theorem uvSectionSitePairing_colTerm
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (ℓ ℓ' : Fin 4) (α β : JetMultiIndex) (y : Q[T]) :
    ∑ x : Q[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] ((ℓ', α), x)) (finiteVolumeBBFSiteLeg Γ[T] ((ℓ, β), y))‖ ≤
      if infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ then
        c₁ * s ^ (α.order + β.order) / s else 0 := by
  by_cases hfl : infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ
  · rw [if_pos hfl]
    obtain ⟨hn, hb⟩ := uvSectionPlaneLine_l1_le H (infraredLabelFlavor ℓ) α β
    simp only [finiteVolumeBBFSiteLeg, hfl]
    exact (uvSectionPairing_colSum_le G S O hR hC (infraredLabelFlavor ℓ) α β hn y).trans hb
  · rw [if_neg hfl]
    simp [finiteVolumeBBFGridPairing, finiteVolumeBBFSiteLeg, hfl]

/-- The compensator coefficients weighted by the derivative orders of their white slots. -/
theorem uvCompCoefficient_weighted_le (P : PhysicalDispersionSetup) {c₁ s κ₀ κ₁ : ℝ}
    (hc₁ : 0 ≤ c₁) (hs : 0 < s)
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient P w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient P w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient P w (some 1)‖ ≤ κ₁) (w : Fin 2) :
    ∑ a : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w a‖ *
      (c₁ * s ^ ((a.elim JetMultiIndex.zero JetMultiIndex.unit).order) / s) ≤
        c₁ / s * (κ₀ + s * κ₁) := by
  rw [Fintype.sum_option, Fin.sum_univ_two]
  simp only [Option.elim, uvJetOrder_zero, uvJetOrder_unit, pow_zero, pow_one,
    mul_one]
  rw [mul_div_cancel_right₀ _ hs.ne']
  have h0 := hk0 w
  have h1 := hk1 w
  have e : c₁ / s * (κ₀ + s * κ₁) = c₁ / s * κ₀ + c₁ * κ₁ := by field_simp
  rw [e]
  have hc : 0 ≤ c₁ / s := div_nonneg hc₁ hs.le
  nlinarith [mul_le_mul_of_nonneg_left h0 hc, mul_le_mul_of_nonneg_left h1 hc₁,
    norm_nonneg (lastMode_compensatingJetCoefficient P w none)]

private theorem uvJetBlackLabel_inj : Function.Injective jetBlackLabel := by
  intro w w' h
  have := congrArg Fin.val h
  simp only [jetBlackLabel] at this
  exact Fin.ext (by omega)

/-- The product `C Jᵀ` has row sums at most `(c₁ / s) (κ₀ + s κ₁)`. -/
theorem uvNativeSectionCovariance_Jt_rowSum_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) (P : PhysicalDispersionSetup) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient P w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient P w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient P w (some 1)‖ ≤ κ₁)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (u : Fin m) :
    ∑ v, ‖(uvNativeSectionCovariance G O ix *
      (uvFieldNativeSectionCompensator P ix).transpose) u v‖ ≤ c₁ / s * (κ₀ + s * κ₁) := by
  have hs : 0 < s := H.scale_pos
  have hc₁ : 0 ≤ c₁ := H.line_pos.le
  have hJ := uvFieldNativeSectionCompensator_eq_sum_single P ix
  obtain ⟨-, hcol⟩ := uvSingleSum_sums_le (uvCompR ix) (uvCompC ix)
    (fun t : Fin 2 × Option (Fin 2) × Q[T] => lastMode_compensatingJetCoefficient P t.1 t.2.1)
  have hcolJ (w : Fin m) : ∑ v, ‖(uvFieldNativeSectionCompensator P ix).transpose w v‖ ≤
      ∑ t : Fin 2 × Option (Fin 2) × Q[T], if uvCompC ix t = w then
        ‖lastMode_compensatingJetCoefficient P t.1 t.2.1‖ else 0 := by
    simp only [Matrix.transpose_apply]
    rw [hJ]
    exact hcol w
  refine (uvProd_rowSum_le_weighted _ _ _ hcolJ u).trans ?_
  rcases hu : ix u with ⟨⟨ℓ, α⟩, x⟩
  have e : ∑ w, ‖uvNativeSectionCovariance G O ix u w‖ *
      ∑ t : Fin 2 × Option (Fin 2) × Q[T], (if uvCompC ix t = w then
        ‖lastMode_compensatingJetCoefficient P t.1 t.2.1‖ else 0) =
      ∑ t : Fin 2 × Option (Fin 2) × Q[T], ‖uvNativeSectionCovariance G O ix u (uvCompC ix t)‖ *
        ‖lastMode_compensatingJetCoefficient P t.1 t.2.1‖ := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp [mul_ite]
  rw [e]
  have hrow (w' : Fin 2) (a : Option (Fin 2)) :
      ∑ x' : Q[T], ‖uvNativeSectionCovariance G O ix u (uvCompC ix (w', a, x'))‖ ≤
        if w' = infraredLabelFlavor ℓ then
          c₁ * s ^ (α.order + (a.elim JetMultiIndex.zero JetMultiIndex.unit).order) / s
        else 0 := by
    have h := uvSectionSitePairing_rowTerm G S O hR hC H ℓ (jetWhiteLabel w') α
      (a.elim JetMultiIndex.zero JetMultiIndex.unit) x
    simp only [uvNativeSectionCovariance_apply, uvCompC, Equiv.apply_symm_apply, hu]
    simpa only [uvFlavor_white] using h
  calc ∑ t : Fin 2 × Option (Fin 2) × Q[T], ‖uvNativeSectionCovariance G O ix u (uvCompC ix t)‖ *
        ‖lastMode_compensatingJetCoefficient P t.1 t.2.1‖
      = ∑ w' : Fin 2, ∑ a : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w' a‖ *
          ∑ x' : Q[T], ‖uvNativeSectionCovariance G O ix u (uvCompC ix (w', a, x'))‖ := by
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x' _ => mul_comm _ _
    _ ≤ ∑ w' : Fin 2, ∑ a : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P w' a‖ *
          (if w' = infraredLabelFlavor ℓ then
            c₁ * s ^ (α.order + (a.elim JetMultiIndex.zero JetMultiIndex.unit).order) / s
          else 0) :=
        Finset.sum_le_sum fun w' _ => Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hrow w' a) (norm_nonneg _)
    _ = ∑ a : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P (infraredLabelFlavor ℓ) a‖ *
          (c₁ * s ^ (α.order + (a.elim JetMultiIndex.zero JetMultiIndex.unit).order) / s) := by
        rw [Finset.sum_eq_single (infraredLabelFlavor ℓ)]
        · simp
        · intro w' _ hne
          simp [hne]
        · simp
    _ ≤ ∑ a : Option (Fin 2), ‖lastMode_compensatingJetCoefficient P (infraredLabelFlavor ℓ) a‖ *
          (c₁ * s ^ ((a.elim JetMultiIndex.zero JetMultiIndex.unit).order) / s) := by
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hs.le hs1 (Nat.le_add_left _ _)) hc₁) hs.le
    _ ≤ c₁ / s * (κ₀ + s * κ₁) := uvCompCoefficient_weighted_le P hc₁ hs hk0 hk1 _

/-- The product `C Jᵀ` has column sums at most `2 #JetMultiIndex (c₁ / s) (κ₀ + s κ₁)`. -/
theorem uvNativeSectionCovariance_Jt_colSum_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) (P : PhysicalDispersionSetup) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient P w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient P w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient P w (some 1)‖ ≤ κ₁)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (v : Fin m) :
    ∑ u, ‖(uvNativeSectionCovariance G O ix *
      (uvFieldNativeSectionCompensator P ix).transpose) u v‖ ≤
        2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) := by
  have hs : 0 < s := H.scale_pos
  have hc₁ : 0 ≤ c₁ := H.line_pos.le
  have hJ := uvFieldNativeSectionCompensator_eq_sum_single P ix
  let g : Fin m → ℝ := fun w => ∑ u, ‖uvNativeSectionCovariance G O ix u w‖
  have hg : ∀ w, 0 ≤ g w := fun w => Finset.sum_nonneg fun _ _ => norm_nonneg _
  -- the column mass of `C` at a white slot
  have hgc (t : Fin 2 × Option (Fin 2) × Q[T]) : g (uvCompC ix t) ≤
      2 * (Fintype.card JetMultiIndex *
        (c₁ * s ^ ((t.2.1.elim JetMultiIndex.zero JetMultiIndex.unit).order) / s)) := by
    obtain ⟨w', a, x'⟩ := t
    have h1 : g (uvCompC ix (w', a, x')) = ∑ l : JetLeg × Q[T], ‖finiteVolumeBBFGridPairing Γ[T]
        (G.flavorTwist O) (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] l) (finiteVolumeBBFSiteLeg Γ[T]
          ((jetWhiteLabel w', a.elim JetMultiIndex.zero JetMultiIndex.unit), x'))‖ := by
      simp only [g, uvNativeSectionCovariance_apply, uvCompC, Equiv.apply_symm_apply]
      exact ix.sum_comp (fun l => ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] l) (finiteVolumeBBFSiteLeg Γ[T]
          ((jetWhiteLabel w', a.elim JetMultiIndex.zero JetMultiIndex.unit), x'))‖)
    rw [h1]
    simp only [Fintype.sum_prod_type]
    calc _ ≤ ∑ ℓ : Fin 4, ∑ _α : JetMultiIndex, (if infraredLabelFlavor ℓ = w' then
          c₁ * s ^ ((a.elim JetMultiIndex.zero JetMultiIndex.unit).order) / s else 0) := by
          refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun α _ => ?_
          have h := uvSectionSitePairing_colTerm G S O hR hC H (jetWhiteLabel w') ℓ α
            (a.elim JetMultiIndex.zero JetMultiIndex.unit) x'
          simp only [uvFlavor_white] at h
          refine h.trans ?_
          split_ifs
          · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one hs.le hs1 (Nat.le_add_left _ _)) hc₁) hs.le
          · exact le_rfl
      _ = _ := uvFlavor_sum_ite w' _
  have hJrow := uvSingleSum_weightedRow_le (uvCompR ix) (uvCompC ix)
    (fun t : Fin 2 × Option (Fin 2) × Q[T] => lastMode_compensatingJetCoefficient P t.1 t.2.1)
    g hg v
  rw [← hJ] at hJrow
  have hH : 0 ≤ 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) := by
    have hk := hk0 0
    have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans hk
    have hκ₁ : 0 ≤ κ₁ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hk1 0)
    positivity
  calc ∑ u, ‖(uvNativeSectionCovariance G O ix * (uvFieldNativeSectionCompensator P ix).transpose)
        u v‖
      ≤ ∑ u, ∑ w, ‖uvNativeSectionCovariance G O ix u w‖ *
          ‖uvFieldNativeSectionCompensator P ix v w‖ := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [Matrix.mul_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => ?_)
        rw [norm_mul, Matrix.transpose_apply]
    _ = ∑ w, ‖uvFieldNativeSectionCompensator P ix v w‖ * g w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [g]
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ ∑ t : Fin 2 × Option (Fin 2) × Q[T], if uvCompR ix t = v then
          ‖lastMode_compensatingJetCoefficient P t.1 t.2.1‖ * g (uvCompC ix t) else 0 := hJrow
    _ ≤ ∑ t : Fin 2 × Option (Fin 2) × Q[T], if uvCompR ix t = v then
          ‖lastMode_compensatingJetCoefficient P t.1 t.2.1‖ *
            (2 * (Fintype.card JetMultiIndex * (c₁ * s ^ ((t.2.1.elim JetMultiIndex.zero
              JetMultiIndex.unit).order) / s))) else 0 := by
        refine Finset.sum_le_sum fun t _ => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (hgc t) (norm_nonneg _)
        · exact le_rfl
    _ = ∑ w' : Fin 2, ∑ x' : Q[T], if ix.symm ((jetBlackLabel w', JetMultiIndex.zero), x') = v then
          2 * (Fintype.card JetMultiIndex * ∑ a : Option (Fin 2),
            ‖lastMode_compensatingJetCoefficient P w' a‖ *
              (c₁ * s ^ ((a.elim JetMultiIndex.zero JetMultiIndex.unit).order) / s)) else 0 := by
        simp only [Fintype.sum_prod_type, uvCompR]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        by_cases h : ix.symm ((jetBlackLabel w', JetMultiIndex.zero), x') = v
        · simp only [h, if_true, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
        · simp [h]
    _ ≤ ∑ w' : Fin 2, ∑ x' : Q[T], if ix.symm ((jetBlackLabel w', JetMultiIndex.zero), x') = v then
          2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) else 0 := by
        refine Finset.sum_le_sum fun w' _ => Finset.sum_le_sum fun x' _ => ?_
        split_ifs
        · have := uvCompCoefficient_weighted_le P hc₁ hs hk0 hk1 w'
          calc _ ≤ 2 * (Fintype.card JetMultiIndex * (c₁ / s * (κ₀ + s * κ₁))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity))
                  (by norm_num)
            _ = _ := by ring
        · exact le_rfl
    _ ≤ 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) := by
        have h1 := uvSum_ite_inj_le_one (fun t : Fin 2 × Q[T] =>
          ix.symm ((jetBlackLabel t.1, JetMultiIndex.zero), t.2)) (by
            intro t t' h
            have h' := ix.symm.injective h
            simp only [Prod.mk.injEq] at h'
            exact Prod.ext (uvJetBlackLabel_inj h'.1.1) h'.2) v
        rw [Fintype.sum_prod_type] at h1
        calc _ = (2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁)) *
              ∑ w' : Fin 2, ∑ x' : Q[T],
                (if ix.symm ((jetBlackLabel w', JetMultiIndex.zero), x') = v then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w' _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x' _ => ?_
              split_ifs <;> simp
          _ ≤ (2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁)) * 1 :=
              mul_le_mul_of_nonneg_left h1 hH
          _ = _ := mul_one _

/-- Every row of the receiving coefficient of the native section has `ℓ¹` norm at most
`(1 + c_col b_J) (1 - q)⁻¹`, with `c_col = 2 #JetMultiIndex (c₁ / s)`, `b_J = κ₀ + κ₁` and
`q = c_col (κ₀ + s κ₁) < 1`, uniformly in the volume. -/
theorem uvNativeSection_receive_rowSum_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) (P : PhysicalDispersionSetup) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient P w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient P w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient P w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (u : JetLeg × Q[T]) :
    ∑ l, ‖uvFieldNativeSection_receive ix (uvNativeSectionCovariance G O ix)
      (uvFieldNativeSectionCompensator P ix) u l‖ ≤
        (1 + 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + κ₁)) *
          (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹ := by
  have hs : 0 < s := H.scale_pos
  have hc₁ : 0 ≤ c₁ := H.line_pos.le
  have hκ₀ : 0 ≤ κ₀ := (norm_nonneg _).trans (hk0 0)
  have hκ₁ : 0 ≤ κ₁ := (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hk1 0)
  have hcard : 1 ≤ Fintype.card JetMultiIndex := Fintype.card_pos_iff.mpr ⟨JetMultiIndex.zero⟩
  have hcard' : (1 : ℝ) ≤ Fintype.card JetMultiIndex := by exact_mod_cast hcard
  have hcs : 0 ≤ c₁ / s := div_nonneg hc₁ hs.le
  have hq0 : 0 ≤ 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) := by positivity
  have hJs := (uvFieldNativeSectionCompensator_sums_le P ix (b := κ₀ + κ₁) (fun w => by
    rw [Fintype.sum_option, Fin.sum_univ_two]
    have := hk0 w
    have := hk1 w
    linarith)).1
  refine uvFieldNativeSection_receive_rowSum_le_of_products ix _ _ hq0 hq (by positivity)
    (fun u => ?_) (fun v => uvNativeSectionCovariance_Jt_colSum_le G S O hR hC H hs1 P hk0 hk1
      ix v) hJs (uvNativeSectionCovariance_sums_le G S O hR hC H hs1 ix).2 u
  refine (uvNativeSectionCovariance_Jt_rowSum_le G S O hR hC H hs1 P hk0 hk1 ix u).trans ?_
  have : 0 ≤ c₁ / s * (κ₀ + s * κ₁) := by positivity
  nlinarith

/-- The `ℓ¹` norm over the receiving index of the receiving coefficient of one emitting slot of a
native history: the `ℓ¹` norm of its signed outgoing site weights times twice the row bound of the
section resolvent. -/
theorem uvNativeFieldHistoryReceiving_l1_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
    ∑ z, ‖uvNativeFieldHistoryReceiving G S O ix cut r p z‖ ≤
      (∑ j, ‖((physicalTorusUVSiteLift cut G.twist r G.sites) (physicalTorusOuterWordVector p)) j *
          physicalT3OuterOutgoingSiteUnit T G.twist (r / Real.sqrt cut.cutoff.d.val)
            (r * Real.sqrt cut.cutoff.d.val) (G.sites j).2‖) *
        (2 * ((1 + 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + κ₁)) *
          (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹)) := by
  simp only [uvNativeFieldHistoryReceiving_eq_outerReceive]
  exact uvFieldNativeSection_outerReceive_l1_le G ix _ _ _ _ G.sites _
    (uvNativeSection_receive_rowSum_le G S O hR hC H hs1 _ hk0 hk1 hq ix)

/-- The moduli of the compensator coefficients, in terms of the chart parameter. -/
theorem uvCompCoefficient_norm_none (P : PhysicalDispersionSetup) (w : Fin 2) :
    ‖lastMode_compensatingJetCoefficient P w none‖ = P.s0.1 * ‖P.y.1‖ := by
  have hs : 0 ≤ P.s0.1 := P.s0.2.le
  unfold lastMode_compensatingJetCoefficient
  split_ifs
  · simp [norm_mul, abs_of_nonneg hs]
  · simp [norm_mul, abs_of_nonneg hs]

theorem uvCompCoefficient_norm_some (P : PhysicalDispersionSetup) (w a : Fin 2) :
    ‖lastMode_compensatingJetCoefficient P w (some a)‖ =
      ‖if a = 0 then P.y.2.1 else P.y.2.2‖ := by
  by_cases ha : a = 0 <;> by_cases hw : w = 0 <;>
    simp [lastMode_compensatingJetCoefficient, ha, hw]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
