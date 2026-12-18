-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3Statements
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeScale
public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
public import TiltedIsing.Impl.Transfer.DeletedDeterminantNearestModes
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAbsorbedSymbol
import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Bridge
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
import TiltedIsing.Impl.Transfer.WitnessLastModeTorusVolume
import Mathlib.Tactic

/-! # Native terminal frame for the T3 partition comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

/-- Each flavour of the native grid has a unique nearest index with the
prescribed tie rule. -/
theorem physicalT3_existsUnique_nearest
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) :
    ∃! selected, IsPhysicalT3Nearest G A selected := by
  classical
  let q := physicalT3NativeMomentum G A
  have hmin (w : Fin 2) :
      ∃ k : Fin G.modes, (G.grid k).1 = w ∧
        ∀ i : Fin G.modes, (G.grid i).1 = w →
          ‖q k‖ ≤ ‖q i‖ ∧ (‖q k‖ = ‖q i‖ → k ≤ i) := by
    let S := Finset.univ.filter fun i : Fin G.modes => (G.grid i).1 = w
    have hS : S.Nonempty := ⟨G.grid.symm (w, 1), by simp [S]⟩
    obtain ⟨j, hj, hmin⟩ := S.exists_min_image (fun i => ‖q i‖) hS
    let M := S.filter fun i => ‖q i‖ = ‖q j‖
    have hM : M.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, rfl⟩⟩
    let k := M.min' hM
    obtain ⟨hk, hkj⟩ := Finset.mem_filter.mp (M.min'_mem hM)
    refine ⟨k, (Finset.mem_filter.mp hk).2, ?_⟩
    intro i hi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    exact ⟨hkj ▸ hmin i hiS, fun h => M.min'_le i (Finset.mem_filter.mpr ⟨hiS, h.symm.trans hkj⟩)⟩
  choose selected hflavour hselected using hmin
  refine ⟨selected, ⟨hflavour, fun i => hselected (G.grid i).1 i rfl⟩, ?_⟩
  intro other hother
  funext w
  have h₁ := hselected w (other w) (hother.1 w)
  have h₂ := hother.2 (selected w)
  change ‖q (other (G.grid (selected w)).1)‖ ≤ ‖q (selected w)‖ ∧
    (‖q (other (G.grid (selected w)).1)‖ = ‖q (selected w)‖ →
      other (G.grid (selected w)).1 ≤ selected w) at h₂
  rw [hflavour w] at h₂
  have h := le_antisymm h₂.1 h₁.1
  exact le_antisymm (h₂.2 h) (h₁.2 h.symm)

private theorem nativeGrid_projection_dist
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (i : Fin G.modes) :
    let p := A.shell.p (G.grid i).1
    let q := physicalT3NativeMomentum G A i
    let k := rgFourierProjection (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    rgFourierProjection (p + q) = k ∧ ‖q‖ = dist k (rgFourierProjection p) := by
  intro p q k
  have hq : q = lastModeCenteredMomentum (k - rgFourierProjection p) :=
    (physicalTorusUVGridMomentum_eq_chartDifference G (physicalNativeShellChart A) i).trans
      (lastModeCenteredMomentum_projection_sub _ _).symm
  refine ⟨?_, (congrArg norm hq).trans (lastModeCenteredMomentum_norm_sub _ _)⟩
  let positivePeriod : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hadd : rgFourierProjection (p + q) = rgFourierProjection p + rgFourierProjection q := by
    apply Prod.ext <;> simp [rgFourierProjection]
  have hcenter (m : FourierTorus) : rgFourierProjection (lastModeCenteredMomentum m) = m := by
    apply Prod.ext
    · exact (AddCircle.equivIco (2 * Real.pi) (-Real.pi)).symm_apply_apply m.1
    · exact (AddCircle.equivIco (2 * Real.pi) (-Real.pi)).symm_apply_apply m.2
  rw [hadd, hq, hcenter, add_comm, sub_add_cancel]

/-- The two indices in the native source calculation project to nearest
momenta on the grid of the zero-source deleted determinant. -/
theorem IsPhysicalT3Nearest.isNearestRgMomentum
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData} {selected : Fin 2 → Fin G.modes}
    (h : IsPhysicalT3Nearest G A selected) (w : Fin 2) :
    IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      (rgFourierProjection (A.shell.p w))
      (rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))) := by
  let q := physicalT3NativeMomentum G A
  let k i := rgFourierProjection (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  have hp : rgFourierProjection (A.shell.p w + q (selected w)) = k (selected w) := by
    simpa only [h.1 w] using (nativeGrid_projection_dist G A (selected w)).1
  rw [hp]
  refine ⟨torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T G.twist _, ?_⟩
  intro l hl
  obtain ⟨η, hη⟩ := witnessLastMode_exists_actualCharacter T G.twist l hl
  let i := G.grid.symm (w, η⁻¹)
  have hi : (G.grid i).1 = w := by simp [i]
  have hk : k i = l := by
    simpa only [k, i, Equiv.apply_symm_apply, inv_inv, rgFourierProjection] using hη
  have hq (j : Fin G.modes) (hj : (G.grid j).1 = w) :
      ‖q j‖ = dist (k j) (rgFourierProjection (A.shell.p w)) := by
    simpa only [hj] using (nativeGrid_projection_dist G A j).2
  rw [← hq (selected w) (h.1 w), ← hk, ← hq i hi]
  simpa only [hi] using (h.2 i).1

/-- The reciprocal-grid covering radius bounds the native
displacement in the product norm and transfers to the Euclidean norm. -/
theorem IsPhysicalT3Nearest.coveringRadius
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData} {selected : Fin 2 → Fin G.modes}
    (h : IsPhysicalT3Nearest G A selected) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H)
    (w : Fin 2) :
    let radius := (2 * Real.pi) * (H / (T.scale : ℝ))
    ‖physicalT3NativeMomentum G A (selected w)‖ ≤ radius ∧
      momentumNorm (physicalT3NativeMomentum G A (selected w)) ≤ Real.sqrt 2 * radius := by
  intro radius
  let p := rgFourierProjection (A.shell.p w)
  obtain ⟨l, hl, hcover⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
    ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) (rgKasteleynModeShift T G.twist) p
  have hn := (h.isNearestRgMomentum w).2 l hl
  have hq := nativeGrid_projection_dist G A (selected w)
  have hdist : ‖physicalT3NativeMomentum G A (selected w)‖ = dist
      (rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))) p := by
    rw [show rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w)) = _ from
      by simpa only [h.1 w] using hq.1]
    simpa only [p, h.1 w] using hq.2
  have hr : ‖physicalT3NativeMomentum G A (selected w)‖ ≤ radius := hdist.le.trans (hn.trans hcover)
  exact ⟨hr, (momentumNorm_le_sqrt_two_mul_productNorm _).trans
    (mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _))⟩

/-- The unselected modes in each flavour satisfy the half-mesh
separation bound, including at product-metric ties. -/
theorem IsPhysicalT3Nearest.unselected_norm_ge
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData} {selected : Fin 2 → Fin G.modes}
    (h : IsPhysicalT3Nearest G A selected) {H : ℝ} (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (i : Fin G.modes)
    (hi : i ≠ selected (G.grid i).1) :
    Real.pi / (2 * (H * (T.scale : ℝ))) ≤ ‖physicalT3NativeMomentum G A i‖ := by
  let w := (G.grid i).1
  let p := rgFourierProjection (A.shell.p w)
  let k j := rgFourierProjection (torusFirstStepActualModeMomentum G.twist (G.grid j).2⁻¹)
  have hsel : rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w)) =
      k (selected w) := by
    simpa only [h.1 w] using (nativeGrid_projection_dist G A (selected w)).1
  have hNear := h.isNearestRgMomentum w
  rw [hsel] at hNear
  have hik : k (selected w) ≠ k i := by
    intro he
    have hc := lastMode_actualMomentum_injective T G.twist he
    have hc' := congrArg Inv.inv hc
    apply hi
    apply G.grid.injective
    exact Prod.ext (h.1 w).symm (by simpa only [inv_inv] using hc'.symm)
  rw [(nativeGrid_projection_dist G A i).2]
  exact dist_ge_of_ne_nearestRgMomentum (rgKasteleynModeTorus T) hH
    ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) _ hNear
    (torusFirstStepActualModeMomentum_mem_rgKasteleynGrid T G.twist _) hik

private theorem native_nearest_adaptedNorm_le
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData} {selected : Fin 2 → Fin G.modes}
    (h : IsPhysicalT3Nearest G A selected) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H)
    (w : Fin 2) :
    momentumNorm (A.A (physicalT3NativeMomentum G A (selected w))) ≤
      Real.sqrt 2 * (‖A.A.toContinuousLinearMap‖ * ((2 * Real.pi) * (H / (T.scale : ℝ)))) := by
  apply (momentumNorm_le_sqrt_two_mul_productNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  exact (A.A.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h.coveringRadius hshape w).1 (norm_nonneg _))

/-- At any stop whose scale covers the adapted reciprocal cell, the
product-nearest modes lie on the native Euclidean cutoff plateau. -/
theorem IsPhysicalT3Nearest.plateau_of_coveringRadius
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData} {selected : Fin 2 → Fin G.modes}
    (h : IsPhysicalT3Nearest G A selected) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H)
    (J : ℕ)
    (hscale : Real.sqrt 2 * (‖A.A.toContinuousLinearMap‖ *
      ((2 * Real.pi) * (H / (T.scale : ℝ)))) ≤ infraredScale A.shell J)
    (w : Fin 2) : nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A (selected w)) = 1 := by
  let q := physicalT3NativeMomentum G A (selected w)
  have hs : 0 < infraredScale A.shell J := div_pos A.shell.dStar.property (by positivity)
  apply (nativeAdaptedInfraredCutoff_spec A J).2.1
  change momentumNorm (A.A ((infraredScale A.shell J)⁻¹ • q)) ≤ 1
  rw [map_smul, referenceLattice_momentumNorm_smul (inv_pos.mpr hs), inv_mul_eq_div, div_le_one hs]
  exact (native_nearest_adaptedNorm_le h hshape w).trans hscale

/-- The product-nearest indices satisfy the full native terminal geometry
at a stop with the covering-radius margin. At every earlier shell the
two cutoffs are one on each chosen mode, so their difference vanishes
also at the inner face of the last regular shell. -/
theorem physicalT3_terminalGeometry_of_coveringRadius
    {T : RGTorusShape} {G : CoefficientRgSampledPhysicalGrid T}
    {A : AdaptedInfraredCutoffData} {selected : Fin 2 → Fin G.modes}
    (h : IsPhysicalT3Nearest G A selected) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j) (J : ℕ) (hJ : 2 ≤ J) (lo hi : ℝ)
    (hlo : lo ≤ (T.scale : ℝ) * infraredScale A.shell J)
    (hhi : (T.scale : ℝ) * infraredScale A.shell J ≤ hi)
    (hscale : Real.sqrt 2 * (‖A.A.toContinuousLinearMap‖ *
      ((2 * Real.pi) * (H / (T.scale : ℝ)))) ≤ infraredScale A.shell J) :
    PhysicalT3TerminalGeometry G A u selected J lo hi := by
  refine ⟨hJ, hlo, hhi, h, h.plateau_of_coveringRadius hshape J hscale, ?_⟩
  intro j hj w i
  let D := physicalNativeShellChart A
  let q := physicalT3NativeMomentum G A (selected w)
  have hq := (native_nearest_adaptedNorm_le h hshape w).trans hscale
  have hχ (l : ℕ) (hl : l ≤ J) : adaptedInfraredCutoff D l q = 1 := by
    have hs : 0 < infraredScale A.shell l := div_pos A.shell.dStar.property (by positivity)
    have hle : infraredScale A.shell J ≤ infraredScale A.shell l :=
      div_le_div_of_nonneg_left A.shell.dStar.property.le (pow_pos zero_lt_two l)
        (pow_le_pow_right₀ one_le_two hl)
    apply D.shell.chi_one
    change momentumNorm (A.A ((infraredScale A.shell l)⁻¹ • q)) ≤ 1
    rw [map_smul, referenceLattice_momentumNorm_smul (inv_pos.mpr hs), inv_mul_eq_div, div_le_one hs]
    exact hq.trans hle
  have hcut : adaptedInfraredShellCutoff D j q = 0 :=
    sub_eq_zero.mpr ((hχ j hj.le).trans (hχ (j + 1) hj).symm)
  have hc : criticalComplexShells D (physicalShellRatio (u j).1) false j (G.grid (selected w)).1 q = 0 := by
    simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier, hcut, Complex.ofReal_zero,
      zero_div, mul_zero]
  rw [physicalTorusGridMatrix_eq_grid]
  change (Matrix.diagonal _) (selected w) i = 0 ∧ (Matrix.diagonal _) i (selected w) = 0
  by_cases he : i = selected w
  · subst i
    have hq' : finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist A) (G.grid (selected w)) = q := rfl
    simpa only [Matrix.diagonal_apply_eq, hq', and_self] using hc
  · exact ⟨Matrix.diagonal_apply_ne _ (Ne.symm he), Matrix.diagonal_apply_ne _ he⟩

/-- At zero amplitude the full native UV polynomial is independent of
the declared source support on this grid and member. -/
theorem physicalT3_compensatedUV_zero_support
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (E E' : Finset CoefficientRgEdge) :
    physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E 0 =
      physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E' 0 := by
  have hzero (A : Finset CoefficientRgEdge) :
      torusFirstStepProjectSources T A (0 : CoefficientRgFiniteSource A) = 0 := by
    funext e
    simp [torusFirstStepProjectSources]
  simp only [physicalTorusCompensatedUVPolynomial, hzero, lastModeSampledSourceSpatialInput_zero]

/-- The common native sourced and zero-source stopped polynomial in the
four selected variables after the `√N` conversion of the normalized
fields. The reference normalization and both selected indices come from
the single native frame. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
@[expose] def physicalT3NativeStoppedPolynomial
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (UV : Algebra G.modes) : Algebra 2 :=
  ExteriorAlgebra.map
    (diracScalarGeneratorMap (Real.sqrt (T.scale : ℝ) : ℂ) id id)
    (physicalT3TerminalPolynomial G A J (u J).1 selected (physicalT3RegularMoment G A u UV J))

/-- The same-source-independent prefactor bound for the terminal
comparison. Its native zero-source provider is a separate obligation. -/
@[expose] def PhysicalT3NativePrefactorBound (T : RGTorusShape)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ)
    (Δ P : ℂ) (Cp : ℝ) : Prop :=
  ‖P‖ ≤ Cp * hmsosCanonicalSourceNormalization T D Δ

/-- The terminal clause on one native frame. The polynomial is normalized
by the native zero-source augmentation, and the physical Berezin identity
uses the deleted determinant and Jacobian on that frame. The only
named input to the terminal estimate is the native prefactor bound.
The two physical partition evaluations use the same prefactor. -/
@[expose] def PhysicalT3NativeTerminalAt
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (hy : G.twist 0 = 1)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    (selected : Fin 2 → Fin G.modes) (lo hi Cp : ℝ)
    (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ)
    (response : ∀ E : Finset CoefficientRgEdge, CoefficientRgFiniteSource E → ℂ)
    (R C : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) : Prop :=
  let J := S.J
  let A := movingNativeChart O
  let chart := physicalNativeShellChart A
  let q := physicalT3NativeMomentum G A
  let mode v := rgFourierProjection (chart.shell.p v + q (selected v))
  let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
    D (mode 0) (mode 1)
  let Z := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
  let jacobian := (Z / (T.scale : ℂ)) ^ 2
  let volume : ℝ := (T.basis.a * T.basis.d - T.basis.b * T.basis.c).natAbs
  let W E X := physicalT3NativeStoppedPolynomial G A u J selected
    (physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E X)
  let aug := grassmannScalarPart 2 (W ∅ 0)
  PhysicalT3TerminalGeometry G A u selected J lo hi ∧
    Z ≠ 0 ∧ S.scale = ((T.scale : ℂ) / Z) ^ (1 / 2 : ℂ) ∧ aug ≠ 0 ∧
    ∃ (phase rem : ℂ), ‖phase‖ = 1 ∧
      let P := phase * Complex.exp ((volume : ℂ) * Δ) * (Z^2)⁻¹ * jacobian *
        det * Complex.exp rem
      (∀ (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E),
        rgBerezin F β hβ ξ hξ T hT w G.twist hy (torusFirstStepProjectSources T E X) =
          P * berezin 2 (aug⁻¹ • W E X)) ∧
      rgBerezin F β hβ ξ hξ T hT w G.twist hy (fun _ => 0) =
        P * berezin 2 (aug⁻¹ • W ∅ 0) ∧
      (PhysicalT3NativePrefactorBound T D Δ P Cp →
        ∀ (E : Finset CoefficientRgEdge), max (N ∅) (N E) ≤ (T.scale : ℕ) →
        ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R E →
          ‖rgBerezin F β hβ ξ hξ T hT w G.twist hy (torusFirstStepProjectSources T E X) -
            Complex.exp (response E X) *
              rgBerezin F β hβ ξ hξ T hT w G.twist hy (fun _ => 0)‖ ≤
            C E * (T.scale : ℝ) ^ (-(1 / 2) : ℝ) * hmsosCanonicalSourceNormalization T D Δ)

end

end TiltedIsing.Impl.RG.Packet3
