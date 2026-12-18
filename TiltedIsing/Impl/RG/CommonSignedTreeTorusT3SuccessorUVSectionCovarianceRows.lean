-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCovariancePairingRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionResolventRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSameTreeWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVResidualChange
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeLongRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortBounds
import Mathlib.Tactic

/-! # Row and column sums of the section covariance of the native receiving layer

The covariance matrix `C` in `uvNativeFieldHistoryReceiving` is the masked Fourier sum of the
unabsorbed integrated diagonal. It equals the periodic-gauge pairing of the planar differentiated
line, whence its row and column sums over the torus are at most `2 #JetMultiIndex (c₁ / s)`,
uniformly in the volume. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51
open scoped Matrix

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The section covariance `C` of `uvNativeFieldHistoryReceiving`. -/
@[expose] noncomputable def uvNativeSectionCovariance {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) : Matrix (Fin m) (Fin m) ℂ :=
  let τ := G.flavorTwist O
  let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
  let I := coefficientRgRetainedCutoffModes O 0 q
  let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
  let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
    finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
  let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
    finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
  (B₀ * M) * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * (W₀ * M).transpose

/-- The receiving coefficient of a history is the outer receiving coefficient on the section
covariance and the onsite compensator. -/
theorem uvNativeFieldHistoryReceiving_eq_outerReceive {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (frame : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (cut : TorusFirstStepCutoff) (r : ℝ)
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) (z : JetLeg × Q[T]) :
    uvNativeFieldHistoryReceiving G frame O ix cut r p z =
      uvFieldNativeSection_outerReceive G ix (uvNativeSectionCovariance G O ix)
        (uvFieldNativeSectionCompensator (sourceFastSetup frame.family frame.member) ix)
        (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
        ((physicalTorusUVSiteLift cut G.twist r G.sites) (physicalTorusOuterWordVector p)) z :=
  rfl

private theorem uvIntegratedDiagonal_supported {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData) (i : Fin G.modes)
    (hi : i ∉ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) ∘ G.grid)) :
    physicalTorusUVIntegratedDiagonal G O 0 i = 0 := by
  let q := finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) ∘ G.grid
  have ho : adaptedInfraredCutoff O 0 (q i) = 0 := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hn : nativeAdaptedInfraredCutoff (movingNativeChart O) (if (0 : Fin 2) = 0 then 0 else 1)
      (q i) = 0 := by
    by_contra h
    exact zero_ne_one (ho.symm.trans (movingNativeChart_outer_plateau O _ _ h))
  change ((adaptedInfraredCutoff O 0 (q i) -
    nativeAdaptedInfraredCutoff (movingNativeChart O) (if (0 : Fin 2) = 0 then 0 else 1) (q i) :
      ℝ) : ℂ) / localDispersion O.shell (G.grid i).1 (q i) = 0
  rw [ho, hn, sub_self, Complex.ofReal_zero, zero_div]

private theorem uv_triple_apply {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (B W : Matrix ι κ ℂ) (m d : κ → ℂ) (a b : ι) :
    ((B * Matrix.diagonal m) * Matrix.diagonal d * (W * Matrix.diagonal m).transpose) a b =
      ∑ k, B a k * m k * d k * (W b k * m k) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.mul_diagonal]

/-- The section covariance is the periodic-gauge pairing of the unabsorbed integrated diagonal. -/
theorem uvNativeSectionCovariance_apply {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Q[T]) (a b : Fin m) :
    uvNativeSectionCovariance G O ix a b =
      finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] (ix a)) (finiteVolumeBBFSiteLeg Γ[T] (ix b)) := by
  have hτ : ∀ w x, ‖G.flavorTwist O w x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p (physicalTorusBoundary G)
      (fun z => by simp [physicalTorusBoundary, torusFirstStepOrientationCharacter_norm])
  rw [finiteVolumeBBFGridPairing_eq_sum _ _ hτ, ← G.grid.sum_comp]
  unfold uvNativeSectionCovariance
  refine (uv_triple_apply _ _ _ _ a b).trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show vacuumPlanarSectionDiagonal O 0 (G.grid k).1
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) (G.grid k)) =
      physicalTorusUVIntegratedDiagonal G O 0 k from rfl]
  by_cases hk : k ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist O) ∘ G.grid)
  · simp only [hk, if_true]
    ring
  · simp only [hk, ite_false, uvIntegratedDiagonal_supported G O k hk]
    ring

private theorem uvFlavorCount (w : Fin 2) :
    (Finset.univ.filter fun ℓ : Fin 4 => infraredLabelFlavor ℓ = w).card = 2 := by
  fin_cases w <;> decide

private theorem uvLine_l1_le_div {O : AdaptedInfraredCutoffData} {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) (w : Fin 2) (b c : JetMultiIndex) :
    Summable (fun z => ‖uvSectionPlaneLine O w b c z‖) ∧
      ∑' z, ‖uvSectionPlaneLine O w b c z‖ ≤ c₁ / s := by
  obtain ⟨hn, hb⟩ := uvSectionPlaneLine_l1_le H w b c
  refine ⟨hn, hb.trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right H.line_pos.le
    (pow_le_one₀ H.scale_pos.le hs1)) H.scale_pos.le

/-- Row sums of the site-labelled pairing over the section. -/
theorem uvSectionSitePairing_rowSum_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) (a : JetLeg × Q[T]) :
    ∑ l : JetLeg × Q[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] a) (finiteVolumeBBFSiteLeg Γ[T] l)‖ ≤
      2 * (Fintype.card JetMultiIndex * (c₁ / s)) := by
  obtain ⟨⟨ℓ, α⟩, x⟩ := a
  have hterm (ℓ' : Fin 4) (β : JetMultiIndex) :
      ∑ y : Q[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] ((ℓ, α), x)) (finiteVolumeBBFSiteLeg Γ[T] ((ℓ', β), y))‖ ≤
        if infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ then c₁ / s else 0 := by
    by_cases hfl : infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ
    · rw [if_pos hfl]
      obtain ⟨hn, hb⟩ := uvLine_l1_le_div H hs1 (infraredLabelFlavor ℓ) α β
      simp only [finiteVolumeBBFSiteLeg, hfl]
      exact (uvSectionPairing_rowSum_le G S O hR hC (infraredLabelFlavor ℓ) α β hn x).trans hb
    · rw [if_neg hfl]
      have hne : ¬ (infraredLabelFlavor ℓ = infraredLabelFlavor ℓ') := fun h => hfl h.symm
      simp [finiteVolumeBBFGridPairing, finiteVolumeBBFSiteLeg, hne]
  calc _ = ∑ ℓ' : Fin 4, ∑ β : JetMultiIndex, ∑ y : Q[T], ‖finiteVolumeBBFGridPairing Γ[T]
        (G.flavorTwist O) (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] ((ℓ, α), x)) (finiteVolumeBBFSiteLeg Γ[T] ((ℓ', β), y))‖ := by
        simp only [Fintype.sum_prod_type]
    _ ≤ ∑ ℓ' : Fin 4, ∑ β : JetMultiIndex,
          (if infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ then c₁ / s else 0) :=
        Finset.sum_le_sum fun ℓ' _ => Finset.sum_le_sum fun β _ => hterm ℓ' β
    _ = 2 * (Fintype.card JetMultiIndex * (c₁ / s)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        have hc : (∑ ℓ' : Fin 4, if infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ then c₁ / s
            else 0) = 2 * (c₁ / s) := by
          rw [← Finset.sum_filter, Finset.sum_const, uvFlavorCount, nsmul_eq_mul]
          norm_num
        rw [hc]
        ring

/-- Column sums of the site-labelled pairing over the section. -/
theorem uvSectionSitePairing_colSum_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) (b : JetLeg × Q[T]) :
    ∑ l : JetLeg × Q[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] l) (finiteVolumeBBFSiteLeg Γ[T] b)‖ ≤
      2 * (Fintype.card JetMultiIndex * (c₁ / s)) := by
  obtain ⟨⟨ℓ, β⟩, y⟩ := b
  have hterm (ℓ' : Fin 4) (α : JetMultiIndex) :
      ∑ x : Q[T], ‖finiteVolumeBBFGridPairing Γ[T] (G.flavorTwist O)
        (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] ((ℓ', α), x)) (finiteVolumeBBFSiteLeg Γ[T] ((ℓ, β), y))‖ ≤
        if infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ then c₁ / s else 0 := by
    by_cases hfl : infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ
    · rw [if_pos hfl]
      obtain ⟨hn, hb⟩ := uvLine_l1_le_div H hs1 (infraredLabelFlavor ℓ) α β
      simp only [finiteVolumeBBFSiteLeg, hfl]
      exact (uvSectionPairing_colSum_le G S O hR hC (infraredLabelFlavor ℓ) α β hn y).trans hb
    · rw [if_neg hfl]
      simp [finiteVolumeBBFGridPairing, finiteVolumeBBFSiteLeg, hfl]
  calc _ = ∑ ℓ' : Fin 4, ∑ α : JetMultiIndex, ∑ x : Q[T], ‖finiteVolumeBBFGridPairing Γ[T]
        (G.flavorTwist O) (fun w q => vacuumPlanarSectionDiagonal O 0 w q)
        (finiteVolumeBBFSiteLeg Γ[T] ((ℓ', α), x)) (finiteVolumeBBFSiteLeg Γ[T] ((ℓ, β), y))‖ := by
        simp only [Fintype.sum_prod_type]
    _ ≤ ∑ ℓ' : Fin 4, ∑ α : JetMultiIndex,
          (if infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ then c₁ / s else 0) :=
        Finset.sum_le_sum fun ℓ' _ => Finset.sum_le_sum fun α _ => hterm ℓ' α
    _ = 2 * (Fintype.card JetMultiIndex * (c₁ / s)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        have hc : (∑ ℓ' : Fin 4, if infraredLabelFlavor ℓ' = infraredLabelFlavor ℓ then c₁ / s
            else 0) = 2 * (c₁ / s) := by
          rw [← Finset.sum_filter, Finset.sum_const, uvFlavorCount, nsmul_eq_mul]
          norm_num
        rw [hc]
        ring

/-- The section covariance has row and column sums at most `2 #JetMultiIndex (c₁ / s)`,
uniformly in the volume. -/
theorem uvNativeSectionCovariance_sums_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) :
    (∀ u, ∑ v, ‖uvNativeSectionCovariance G O ix u v‖ ≤
      2 * (Fintype.card JetMultiIndex * (c₁ / s))) ∧
    (∀ v, ∑ u, ‖uvNativeSectionCovariance G O ix u v‖ ≤
      2 * (Fintype.card JetMultiIndex * (c₁ / s))) := by
  constructor
  · intro u
    rw [← ix.symm.sum_comp]
    simp only [uvNativeSectionCovariance_apply, Equiv.apply_symm_apply]
    exact uvSectionSitePairing_rowSum_le G S O hR hC H hs1 (ix u)
  · intro v
    rw [← ix.symm.sum_comp]
    simp only [uvNativeSectionCovariance_apply, Equiv.apply_symm_apply]
    exact uvSectionSitePairing_colSum_le G S O hR hC H hs1 (ix v)

/-- The `ℓ¹` norm over the receiving index of one outer receiving coefficient is at most the
`ℓ¹` norm of its signed site weights times twice the row bound of the section resolvent. -/
theorem uvFieldNativeSection_outerReceive_l1_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m d : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (v : GeneratorSpace d)
    {Λ : ℝ} (hrow : ∀ u, ∑ l, ‖uvFieldNativeSection_receive ix C J u l‖ ≤ Λ) :
    ∑ l, ‖uvFieldNativeSection_outerReceive G ix C J rB rW out v l‖ ≤
      (∑ j, ‖v j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) * (2 * Λ) := by
  unfold uvFieldNativeSection_outerReceive
  dsimp only
  calc ∑ l, ‖∑ j, (v j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2) *
        ∑ w : Fin 2, uvFieldNativeSection_receive ix C J
          ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (out j).1) l‖
      ≤ ∑ l, ∑ j, ‖v j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖ *
          ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
          ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (out j).1) l‖ := by
        refine Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
    _ = ∑ j, ‖v j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖ *
          ∑ w : Fin 2, ∑ l, ‖uvFieldNativeSection_receive ix C J
          ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (out j).1) l‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ∑ j, ‖v j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖ * (2 * Λ) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc _ ≤ ∑ w : Fin 2, Λ := Finset.sum_le_sum fun w _ => hrow _
          _ = 2 * Λ := by simp
    _ = _ := by rw [Finset.sum_mul]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer Weak51
open scoped InnerProductSpace

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Gram representations for the full torus covariance and its zero-period principal image,
restricted to the same black/white residual-slot maps of one history. The full Gram uses the
normalized spectral mass; the principal Gram uses the weighted lattice-row mass. -/
theorem physicalT3_uvSameHistory_fullPrincipalGram
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
    {q : ℕ} (l m : Fin q → Fin (Fintype.card X[T]))
    (x z : Fin q → HexCoord) {g M : ℝ} (hg : 0 ≤ g)
    (hSpec : (Fintype.card X[T] : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ Γ[T]) ℂ,
        ‖physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
          (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ g)
    (hf : Summable (fun t : HexCoord =>
      ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖))
    (hMass : (∑' t : HexCoord,
      ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖) ≤ M) :
    let n := q
    let C : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j (l a) (m b)
    let P : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalVacuumNativeSiteImage S O j (x a) (z b) 0
    let RI := Finset.univ.image (torusFirstStepModeCoordinates ∘ x)
    let RJ := Finset.univ.image (torusFirstStepModeCoordinates ∘ z)
    let I := {v : ℤ × ℤ // v ∈ RI}
    let J := {v : ℤ × ℤ // v ∈ RJ}
    (∃ A B : Fin n → EuclideanSpace ℂ (AddChar (HexCoord ⧸ Γ[T]) ℂ),
      (∀ a b, C a b = ⟪A a, B b⟫_ℂ) ∧
      (∀ a, ‖A a‖ ≤ Real.sqrt g) ∧ (∀ b, ‖B b‖ ≤ Real.sqrt g)) ∧
    (∃ U W : Fin n → EuclideanSpace ℂ (I × J),
      (∀ a b, P a b = ⟪U a, W b⟫_ℂ) ∧
      (∀ a, ‖U a‖ ≤ Real.sqrt M) ∧ (∀ b, ‖W b‖ ≤ Real.sqrt M)) := by
  intro n C P RI RJ I J
  obtain ⟨A₀, B₀, hAB, hA, hB⟩ :=
    physicalVacuumFirstChange_effectiveSite_gram_of_spectralMass
      G S O w d hd hangle hchart hscale hO hinside cut hcut hsep r hr j g hg hSpec
  obtain ⟨U, W, hUW, hU, hW⟩ :=
    physicalVacuumFirstChange_principalGram_of_latticeMass S O j x z hf hMass
  constructor
  · refine ⟨fun a => A₀ (l a), fun b => B₀ (m b), ?_, ?_, ?_⟩
    · intro a b
      exact hAB (l a) (m b)
    · intro a
      exact hA (l a)
    · intro b
      exact hB (m b)
  · exact ⟨U, W, hUW, hU, hW⟩

/-- The weighted column mark for one concrete residual history. The full matrix is the absorbed
torus covariance restricted by `l,m`; its principal matrix is the zero-period image evaluated on
the same `x,z` endpoint arrays. The entrywise error is paid once from the short-image mass. -/
theorem physicalT3_uvSameHistory_columnMark_mass_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (cut : TorusFirstStepCutoff)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (rNative : ℝ) (hrNative : rNative ≠ 0) (j : Fin 2)
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (tree : Finset (ForestPair V)) (_htree : tree ∈ wickSpanningTrees)
    (b v : Fin q → V) (hist : ContractionHistory q tree.toList.length)
    (l m : Fin q → Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (x z : Fin q → HexCoord)
    {g M rGram a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (hrGram : 0 < rGram)
    (hSpec : (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ,
        ‖physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
          (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ g)
    (hMassSummable : Summable (fun t : HexCoord =>
      firstIntegrationSpatialWeight a t *
        ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖))
    (hMass : (∑' t : HexCoord,
      firstIntegrationSpatialWeight a t *
        ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖) ≤ M)
    (hFullHasSum : ∀ i k : Fin (q - tree.toList.length),
      HasSum (physicalVacuumNativeSiteImage S O j
        (x (contractionResidualBlack hist i))
        (z (contractionResidualWhite hist k)))
        (physicalTorusUVEffectiveSiteCovariance G S O cut rNative G.sites j
          (l (contractionResidualBlack hist i))
          (m (contractionResidualWhite hist k))))
    (hshort : ∀ i k : Fin (q - tree.toList.length),
      let diff := torusFirstStepModeCoordinates (x (contractionResidualBlack hist i)) -
        torusFirstStepModeCoordinates (z (contractionResidualWhite hist k))
      momentumNorm (diff.1, diff.2) ≤ vacuumTreeSystole T / 4)
    (hFullCap : Real.sqrt g ≤ rGram) (hPrincipalCap : Real.sqrt M ≤ rGram) :
    let full : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      physicalTorusUVEffectiveSiteCovariance G S O cut rNative G.sites j (l i) (m k)
    let principal : Matrix (Fin q) (Fin q) ℂ := fun i k =>
      physicalVacuumNativeSiteImage S O j (x i) (z k) 0
    (3/4 : ℝ)^(q+q+n) *
      (∑ k, ‖shellResidualColumnIntegral tree b v hist full principal k‖) ≤
      250 * (Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) * M) *
        (rGram^2)^(q-tree.toList.length) / (rGram^2) := by
  intro full principal
  let mass (t : HexCoord) := firstIntegrationSpatialWeight a t *
    ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖
  have hdom (t : HexCoord) :
      ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖ ≤ mass t := by
    dsimp [mass]
    exact le_mul_of_one_le_left (norm_nonneg _) (by
      unfold firstIntegrationSpatialWeight
      exact Real.one_le_exp (mul_nonneg ha (Real.sqrt_nonneg _)))
  have hf : Summable (fun t : HexCoord =>
      ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖) :=
    hMassSummable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  have hUnweighted : (∑' t : HexCoord,
      ‖physicalVacuumNativeLatticeRow S.family S.member O j t‖) ≤ M := by
    exact (hf.tsum_le_tsum hdom hMassSummable).trans hMass
  have hM0 : 0 ≤ M := le_trans (tsum_nonneg fun t => mul_nonneg
      (Real.exp_nonneg _) (norm_nonneg _)) hMass
  have hK : 0 ≤ Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) * M :=
    mul_nonneg (Real.exp_nonneg _) hM0
  have hentry : ∀ i k : Fin (q-tree.toList.length),
      ‖full (contractionResidualBlack hist i) (contractionResidualWhite hist k) -
        principal (contractionResidualBlack hist i) (contractionResidualWhite hist k)‖ ≤
        Real.exp (-a * Real.sqrt (3 * vacuumTreeSystole T / 4)) * M := by
    intro i k
    have hsite := physicalVacuumNativeSite_sub_principal_le_of_quarterSystole
      S O j (x (contractionResidualBlack hist i))
      (z (contractionResidualWhite hist k))
      (physicalTorusUVEffectiveSiteCovariance G S O cut rNative G.sites j
        (l (contractionResidualBlack hist i)) (m (contractionResidualWhite hist k)))
      ha (hshort i k) hMassSummable (hFullHasSum i k)
    dsimp only [full, principal]
    exact hsite.trans (mul_le_mul_of_nonneg_left hMass (Real.exp_nonneg _))
  obtain ⟨⟨A, B, hfull, hA, hB⟩, ⟨U, W, hPrincipal, hU, hW⟩⟩ :=
    physicalT3_uvSameHistory_fullPrincipalGram G S O w d hd hangle hchart hscale hO hinside
      cut hcut hsep rNative hrNative j l m x z hg hSpec hf hUnweighted
  exact shellResidualColumnIntegrals_weighted_mass_le_of_gram_caps
    (n := n) tree b v hist full principal A B U W hfull hPrincipal hrGram hK
    (fun i => le_trans (hA i) hFullCap)
    (fun i => le_trans (hB i) hFullCap)
    (fun i => le_trans (hU i) hPrincipalCap)
    (fun i => le_trans (hW i) hPrincipalCap) hentry

end TiltedIsing.Impl.RG.Packet3
