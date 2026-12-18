-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
public import TiltedIsing.Impl.Transfer.HmsosTunedBoundaryGauge
import TiltedIsing.Impl.Transfer.HmsosSameZeroDeterminants
import TiltedIsing.Impl.Sector.FreeCentralSectorFarQuadrature

/-! # From the zero-source last mode to the common-gauge character estimate -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open Filter Set Topology UnitAddTorus
open scoped BigOperators Classical

noncomputable section

private theorem tunedFreeDet_norm_le (Q : Set OpenDensitySimplex) (hQ : IsCompact Q)
    (H : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ,
      ∀ (T : RGTorusShape), N ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
        ∀ ρ ∈ Q, ∀ x, ‖hmsosTunedFreeCharacterDet ρ T x‖ ≤
          B * Real.exp (freeSectorVolume T * freeSectorPressure (openDensitySimplexReverse ρ)) := by
  have hrev : Continuous openDensitySimplexReverse := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply i.rev).comp continuous_subtype_val
  obtain ⟨B, hB, N, hN⟩ :=
    freeSectorGridProduct_le (openDensitySimplexReverse '' Q) (hQ.image hrev) H
  refine ⟨4 * B, by positivity, N, fun T hT hshape ρ hρ x => ?_⟩
  let θ := (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))
  let σ := openDensitySimplexReverse ρ
  let p := freeSectorVolume T * freeSectorPressure σ
  have hd (u v : Circle × Circle) : dist u v ≤ 2 := by
    rw [Prod.dist_eq]
    apply max_le
    all_goals
      change dist (_ : ℂ) (_ : ℂ) ≤ 2
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans_eq (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)
  have h := hN T hT hshape σ ⟨ρ, hρ, rfl⟩ θ
  have hs (z : Circle × Circle) :
      freeSectorWeightedGridSymbol (fun i => (freeWeights σ i : ℂ)) z =
        freeSectorGridSymbol σ z := rfl
  have hb : Real.exp (-p) * ‖hmsosTunedFreeCharacterDet ρ T x‖ ≤ 4 * B := by
    change Real.exp (-p) * ‖∏ z ∈ freeSectorCharacterGrid T θ,
      freeSectorWeightedGridSymbol (fun i => (freeWeights σ i : ℂ)) z‖ ≤ 4 * B
    simp only [hs]
    refine h.trans ?_
    calc
      _ ≤ (B * 2) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hd _ _) hB.le) (hd _ _)
          dist_nonneg (by positivity)
      _ = 4 * B := by ring
  calc
    _ = Real.exp p * (Real.exp (-p) * ‖hmsosTunedFreeCharacterDet ρ T x‖) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hb (Real.exp_pos p).le

private theorem nativeFullGrid_eq_freeDet (ρ : OpenDensitySimplex) (T : RGTorusShape)
    (x : UnitAddTorus (Fin 2)) :
    (∏ z ∈ freeSectorCharacterGrid T (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1)),
      kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) (freeSectorPrincipalAngles z)) =
    Complex.exp ((freeSectorVolume T : ℂ) * (Real.log (coefficientRgOrientedFreeWeights ρ).a : ℂ)) *
      hmsosTunedFreeCharacterDet ρ T x := by
  let a := (coefficientRgOrientedFreeWeights ρ).a
  have ha : 0 < a := (coefficientRgOrientedFreeWeights ρ).a_pos
  have hs (z : Circle × Circle) :
      kasteleynSymbol (coefficientRgOrientedFreeWeights ρ) (freeSectorPrincipalAngles z) =
        (a : ℂ) * freeSectorWeightedGridSymbol
          (fun i => (freeWeights (openDensitySimplexReverse ρ) i : ℂ)) z := by
    rw [coefficientRgOrientedFreeWeights, densityLiquid_symbol, ← freeSectorGridSymbol_momentumPoint,
      freeSectorMomentumPoint_principalAngles]
    rfl
  let G := freeSectorCharacterGrid T (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))
  simp only [hs, Finset.prod_mul_distrib, Finset.prod_const, hmsosTunedFreeCharacterDet]
  congr 1
  change (a : ℂ) ^ G.card = Complex.exp ((freeSectorVolume T : ℂ) * (Real.log a : ℂ))
  rw [← freeSectorCharacterGrid_card T (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1)),
    Complex.ofReal_natCast, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log ha]

/-- Statement — the proof of Proposition 5.42 [`prop:interacting-central-sector`]. The compact density set, torus
shape bound and tuning constants precede the constants and size threshold.
After the zero-source last-mode estimate at the tuned dispersion, the
same-zero product identity gives the free comparison in boundary-character
coordinates. The error is absolute at every twist. The same complex
bulk scalar appears on both sides of the comparison. -/
theorem hmsosTunedCharacterComparison_of_lastMode
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (H L : ℝ) (hL : 0 ≤ L)
    {C₀ c₀ C₁ : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ᶠ β : ℝ in atTop,
      ∀ {F : RGAdmissible (ℝ × ℝ)} {hb : β ∈ F.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
        {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup},
        ρ ∈ Q → CoefficientRgTunedOutput F β hb ξ hξ MP ρ C₀ c₀ C₁ w P →
        ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
        ∀ (Δ : ℂ) (x : UnitAddTorus (Fin 2)),
          let G := freeSectorCharacterGrid T (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))
          let V := freeSectorVolume T
          let d := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
          let δ := coefficientRgMovingScale C₀ c₀ β
          let Z := hmsosTunedSignedCharacterPartition hb hξ hT w (fun _ => 1) x
          let bulk := Real.exp (V * (hmsosTunedDressedPressure P + Δ.re))
          let a := (coefficientRgOrientedFreeWeights ρ).a
          let cD := hmsosTunedDeterminantCorrection ρ P
          ‖Z - Complex.exp ((V : ℂ) * Δ) *
            (∏ z ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles z))‖ ≤ L * (δ + d) * bulk →
          ‖Z - Complex.exp ((V : ℂ) * (Δ + cD + (Real.log a : ℂ))) *
            hmsosTunedFreeCharacterDet ρ T x‖ ≤ C * (δ + d) * bulk := by
  obtain ⟨B, hB, N, hfree⟩ := tunedFreeDet_norm_le Q hQ H
  obtain ⟨D, hD, htuned⟩ := hmsosTunedSameZeroDeterminants Q hQ H hC₀ hc₀ hC₁
  have hdecay : Tendsto (fun β : ℝ => D * coefficientRgMovingScale C₀ c₀ β) atTop (𝓝 0) := by
    have hpow := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)
    have he := Real.tendsto_exp_atBot.comp
      (((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hc₀)).mpr tendsto_id).comp hpow)
    simpa [coefficientRgMovingScale] using (he.const_mul C₀).const_mul D
  refine ⟨L + 2 * D * B, by positivity, N, ?_⟩
  filter_upwards [htuned, hdecay.eventually (gt_mem_nhds zero_lt_one)] with β htuned hsmall
  intro F hb ξ hξ MP ρ w P hρ ht T hT hN hshape Δ x G V d δ Z bulk a cD hlast
  obtain ⟨_, hpressure, hgrid⟩ := htuned hρ ht
  obtain ⟨η, hη, hid⟩ := hgrid T hshape (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))
    G (by exact Finset.Subset.rfl) (by simp [G])
  rw [nativeFullGrid_eq_freeDet] at hid
  let s := Complex.exp ((V : ℂ) * (Δ + cD + (Real.log a : ℂ)))
  let f := hmsosTunedFreeCharacterDet ρ T x
  let p := freeSectorPressure (openDensitySimplexReverse ρ)
  have hrest : Complex.exp ((V : ℂ) * Δ) *
      (∏ z ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles z)) =
        Complex.exp η * (s * f) := by
    rw [hid]
    dsimp only [s, f, cD, V, a]
    simp only [Complex.exp_add, mul_add]
    ring
  have hs : ‖s‖ * Real.exp (V * p) = bulk := by
    dsimp only [s, bulk]
    rw [Complex.norm_exp, ← Real.exp_add]
    congr 1
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.ofReal_re, hpressure]
    dsimp only [p, a, cD]
    ring
  have hsf : ‖s * f‖ ≤ B * bulk := by
    rw [norm_mul]
    calc
      _ ≤ ‖s‖ * (B * Real.exp (V * p)) :=
        mul_le_mul_of_nonneg_left (hfree T hN hshape ρ hρ x) (norm_nonneg _)
      _ = _ := by rw [mul_left_comm, hs]
  change ‖Z - s * f‖ ≤ _
  rw [hrest] at hlast
  have hη' : ‖η‖ ≤ 1 := hη.trans hsmall.le
  have hδ : 0 ≤ δ := mul_nonneg hC₀.le (Real.exp_pos _).le
  have herror : ‖Complex.exp η * (s * f) - s * f‖ ≤ (2 * D * B) * δ * bulk := by
    rw [← sub_one_mul, norm_mul]
    calc
      _ ≤ (2 * (D * δ)) * (B * bulk) :=
        mul_le_mul ((Complex.norm_exp_sub_one_le hη').trans
          (mul_le_mul_of_nonneg_left hη (by norm_num))) hsf (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ‖Z - Complex.exp η * (s * f)‖ + ‖Complex.exp η * (s * f) - s * f‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * (δ + d) * bulk + (2 * D * B) * δ * bulk := add_le_add hlast herror
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg
          (Nat.cast_nonneg _) _)) (by positivity)) (Real.exp_pos _).le)

/-- The canonical Berezin expansion with the actual finite-source weights
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]). The finite matching index can use its supplied enumeration. -/
def HmsosTunedBerezinMatchingExpansion : Prop :=
  ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1)
    (A : RGTorusEdgeOrbit T → ℂ)
    (matchingFintype : Fintype (RGTorusPerfectEdgeMatching T)),
      rgBerezin F β hb ξ hξ T hT w y hy A =
        ∑ M ∈ @Finset.univ (RGTorusPerfectEdgeMatching T) matchingFintype,
          (rgBerezinMatchingSign M * rgBerezinMatchingEdgeWeight w y M) *
            ((rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1 : ℂ) *
              Complex.exp (∑ e ∈ M.1, A e))

/-- The last-mode and source inputs read with one bulk scalar. The zero-source
estimate is the full dressed product in the proof of Proposition 5.42 [`prop:interacting-central-sector`], written at the
actual Berezin partition with the inverse Fourier Jacobian. The source
estimate is the unnormalized comparison of §5.5.2 [`sec:finite-volume-sources`]. The size
cutoff follows temperature and the finite source set. Both native estimates
apply at the rate dominating tuning and the matched interaction. The
canonical response is requested only if the slice admits a torus. -/
def LastModeAt
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ) : Prop :=
  ∀ (W : Set NormalizedLiquidWeight), IsCompact W →
    ∃ (Δ : ℝ → (ℝ × ℝ) → OpenDensitySimplex →
          LiquidHoneycombWeights → PhysicalDispersionSetup → ℂ)
      (cl Cu L β₀ : ℝ), 0 < cl ∧ 0 < Cu ∧ 0 ≤ L ∧ 0 < β₀ ∧
      ∀ E : Finset CoefficientRgEdge, ∃ r CE : ℝ, 0 < r ∧ 0 < CE ∧
        ∀ β : ℝ, β₀ ≤ β → (hb : β ∈ ((FH K hK).slice β).betaRange) →
          ∃ N : ℕ, ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
            (ρ : OpenDensitySimplex), ρ ∈ Q →
            ∀ (w : LiquidHoneycombWeights) (P : PhysicalDispersionSetup),
              (∃ v ∈ W, v.toLiquidHoneycombWeights = w) →
              let hξβ := coefficientRgMemSliceParameterRange (FH K hK) hξ β
              let Cnative := max C₀ MP.Cd
              let cnative := min c₀ MP.cd
              CoefficientRgTunedOutput ((FH K hK).slice β) β hb ξ hξβ
                MP ρ Cnative cnative C₁ w P →
              let p := hmsosTunedDressedPressure P + (Δ β ξ ρ w P).re
              HmsosTunedBulkNormalizationAt hb hξβ w N cl Cu p ∧
              (∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
                N ≤ (T.scale : ℕ) → ∀ z : Circle × Circle,
                let y := hmsosTunedBoundaryEdgePhases z
                let J := torusFirstStepConvolutionFourierJacobian T y
                let G := freeSectorCharacterGrid T (freeSectorPeriodCharacter T z)
                let V := freeSectorVolume T
                let d := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
                ‖rgBerezin ((FH K hK).slice β) β hb ξ hξβ T hT w y
                      (hmsosTunedBoundaryEdgePhases_zero z) (fun _ => 0) -
                    J⁻¹ * (Complex.exp ((V : ℂ) * Δ β ξ ρ w P) *
                      (∏ u ∈ G, physicalDressedDispersion P (freeSectorPrincipalAngles u)))‖ ≤
                  L * (coefficientRgMovingScale Cnative cnative β + d) * Real.exp (V * p)) ∧
              (((FH K hK).slice β).tori.Nonempty →
                ∃ (ν : StationaryErgodicLozengeLaw) (R : CoefficientRgBulkSourceResponseData ν),
                  CoefficientRgCanonicalInfiniteVolumeLaw ((FH K hK).slice β) hb hξβ w ν ∧
                  r ≤ (R.sourceFunctional E).radius ∧
                  ∀ (T : RGTorusShape) (hT : T ∈ ((FH K hK).slice β).tori),
                    N ≤ (T.scale : ℕ) → ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ r →
                      ∀ (y : Fin 3 → ℂ) (hy : y 0 = 1), (∀ i, ‖y i‖ = 1) →
                        ‖rgBerezin ((FH K hK).slice β) β hb ξ hξβ T hT w y hy
                          (torusFirstStepProjectSources T E A) -
                        Complex.exp ((R.sourceFunctional E).limit A) *
                          rgBerezin ((FH K hK).slice β) β hb ξ hξβ T hT w y hy (fun _ => 0)‖ ≤
                        CE * Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ) *
                          Real.exp (coefficientRgCanonicalVolume T * p))

/-- The original universal `LastModeAt` interface. -/
def HmsosTunedLastModeInputs : Prop :=
  ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex),
    IsCompact Q → ∀ (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ),
      0 < C₀ → 0 < c₀ → 0 < C₁ →
      LastModeAt K hK Q MP C₀ c₀ C₁

private theorem tunedOutput_of_le_movingScale
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hb : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {MP : CoefficientRgMatchedFlowParameters}
    {ρ : OpenDensitySimplex} {w : LiquidHoneycombWeights} {P : PhysicalDispersionSetup}
    {C₀ c₀ C₁ : ℝ} (hβ : 0 ≤ β) (hC₀ : 0 < C₀) (hC₁ : 0 < C₁)
    (ht : CoefficientRgTunedOutput F β hb ξ hξ MP ρ C₀ c₀ C₁ w P) :
    CoefficientRgTunedOutput F β hb ξ hξ MP ρ (max C₀ MP.Cd) (min c₀ MP.cd) C₁ w P := by
  refine ⟨ht.1, ht.2.1, fun j hj k hk => (ht.2.2 j hj k hk).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC₁.le
  unfold coefficientRgMovingScale
  exact mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
      (Real.rpow_nonneg hβ _))) (Real.exp_pos _).le
    (hC₀.le.trans (le_max_left _ _))

private theorem tunedVolume_eq (T : RGTorusShape) :
    freeSectorVolume T = coefficientRgCanonicalVolume T := by
  let e : (HexCoord ⧸ rgPeriodLattice T.basis) ≃ RGTorusBlackVertex T :=
    { toFun := fun q => ⟨(q, true), rfl⟩
      invFun := fun v => v.val.1
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (Prod.ext rfl v.property.symm) }
  rw [freeSectorVolume, coefficientRgCanonicalVolume, Nat.card_congr e, Nat.card_eq_fintype_card]

/-- The dressed-to-free replacement supplies the character field of the
sector comparison uniformly, with one scalar for the zero-source estimate,
normalization and source comparison. -/
theorem hmsosComparisonAt_of_lastModeAt
    (hexpand : HmsosTunedBerezinMatchingExpansion)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (Q : Set OpenDensitySimplex)
    (hQ : IsCompact Q) (MP : CoefficientRgMatchedFlowParameters) (C₀ c₀ C₁ : ℝ)
    (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₁ : 0 < C₁)
    (hlastMode : LastModeAt K hK Q MP C₀ c₀ C₁) : ComparisonAt K hK Q MP C₀ c₀ C₁ := by
  intro W hW
  let F := FH K hK
  obtain ⟨Δ, cl, Cu, L, β₀, hcl, hCu, hL, hβ₀, hlast⟩ :=
    hlastMode W hW
  obtain ⟨C, hC, N₀, hβ⟩ := hmsosTunedCharacterComparison_of_lastMode
    Q hQ F.shapeConstant L hL (hC₀.trans_le (le_max_left C₀ MP.Cd))
    (lt_min hc₀ MP.cd_pos) hC₁
  obtain ⟨β₁, hβ₁⟩ := eventually_atTop.mp hβ
  refine ⟨Δ, cl, Cu, C, max β₀ β₁, hcl, hCu, hC, hβ₀.trans_le (le_max_left _ _), ?_⟩
  intro E
  obtain ⟨r, CE, hr, hCE, hE⟩ := hlast E
  refine ⟨r, CE, hr, hCE, fun β hβ hactive => ?_⟩
  obtain ⟨N, hN⟩ := hE β ((le_max_left _ _).trans hβ) hactive
  refine ⟨max N₀ N, fun ξ hξ ρ hρ w P hw ht => ?_⟩
  have ht' := tunedOutput_of_le_movingScale
    (hβ₀.le.trans ((le_max_left _ _).trans hβ)) hC₀ hC₁ ht
  obtain ⟨hnorm, hchar, hresponse⟩ := hN ξ hξ ρ hρ w P hw ht'
  let hξβ := coefficientRgMemSliceParameterRange F hξ β
  refine ⟨fun T hT hsize => hnorm T hT ((le_max_right _ _).trans hsize), ?_,
    ?_⟩
  · intro T hT hsize _ _ _
    dsimp only
    intro x
    have hshape : rgTorusShapeNorm T ≤ F.shapeConstant :=
      ((F.slice β).bounded_shape T hT).trans (F.shapeConstant_bound β hactive)
    let θ := (AddCircle.toCircle (x 0), AddCircle.toCircle (x 1))
    let z := freeSectorReciprocalCellCenter T θ 1
    have hz : z ∈ freeSectorCharacterGrid T θ := freeSectorReciprocalCellCenter_mem _ _ _
    have hperiod := mem_freeSectorCharacterGrid.mp hz
    let enumeration := Fintype.ofFinite (RGTorusPerfectEdgeMatching T)
    have hsum := hexpand hactive hξβ hT w (hmsosTunedBoundaryEdgePhases z)
      (hmsosTunedBoundaryEdgePhases_zero z) (fun _ => 0) enumeration
    have hgauge := hmsosTunedSignedCharacterPartition_eq_of_berezin hactive hξβ hT w x z hz _ hsum
    simp only [Finset.sum_const_zero, Complex.exp_zero, ← hmsosTunedBoundaryFourierJacobian_eq] at hgauge
    have hbound := hchar T hT ((le_max_right _ _).trans hsize) z
    dsimp only at hbound
    rw [hperiod] at hbound
    have hcomp := hβ₁ β ((le_max_right _ _).trans hβ) hρ ht' T hT
      ((le_max_left _ _).trans hsize) hshape (Δ β ξ ρ w P) x (by
        rw [hgauge, hmsosTunedBoundaryGauge_norm_sub]
        exact hbound)
    simpa only [tunedVolume_eq] using hcomp
  · intro hne
    obtain ⟨ν, R, hν, hrR, hsource⟩ := hresponse hne
    refine ⟨ν, R, hν, hrR, ?_⟩
    intro T hT hsize A hA
    let enumeration := Fintype.ofFinite (RGTorusPerfectEdgeMatching T)
    exact hmsosTunedEdgePhaseComparison_of_berezin hactive hξβ hT w
      (torusFirstStepProjectSources T E A) (Complex.exp ((R.sourceFunctional E).limit A))
      (matchingFintype := enumeration)
      (fun y hy B => hexpand hactive hξβ hT w y hy B enumeration)
      (hsource T hT ((le_max_right _ _).trans hsize) A hA)

/-- Replay the universal tuned-sector comparison on the original last-mode inputs. -/
theorem hmsosTunedSectorComparison_of_lastModeInputs
    (hexpand : HmsosTunedBerezinMatchingExpansion) (h : HmsosTunedLastModeInputs) :
    HmsosTunedSectorComparison := by
  intro K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
  exact hmsosComparisonAt_of_lastModeAt hexpand K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁
    (h K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁)

/-- Named remaining inputs for the interacting central-sector leaf
(Proposition 5.42 [`prop:interacting-central-sector`]). The central free atom uses the external input.
The free normalization and the pressure correction are compiled theorems. -/
structure HmsosInteractingCentralSectorLastModeInputs : Prop where
  ksw : KSWDraft.Theorem1Statement
  matchingExpansion : HmsosTunedBerezinMatchingExpansion
  lastMode : HmsosTunedLastModeInputs

/-- Statement — `prop:interacting-central-sector` (Proposition 5.42 [`prop:interacting-central-sector`]).
Compact slopes, compact densities and tuning parameters precede the mass
and temperature constants. The source disc and error constant follow the
edge set. The size cutoff follows temperature and the edge set. At each
attainable count vector, the leaf quantifies over all tuned outputs.
The sector lower bound uses both smallness thresholds of the proof of Proposition 5.42 [`prop:interacting-central-sector`]
before dividing by the strictly positive canonical partition. -/
theorem hmsosInteractingCentralSectorLeaf_of_lastModeInputs
    (h : HmsosInteractingCentralSectorLastModeInputs) : HmsosInteractingCentralSectorLeaf :=
  hmsosInteractingCentralSectorLeaf_of_inputs
    ⟨h.ksw, hmsosTunedSectorComparison_of_lastModeInputs h.matchingExpansion h.lastMode⟩

/-- The producer takes tuning and last-mode estimates at one physical tuple.
The comparison and central-sector estimates use the same parameters, while the
last-mode estimates use the native rate dominating both scales. -/
theorem qPair_of_jointLastMode
    (ksw : KSWDraft.Theorem1Statement) (matchingExpansion : HmsosTunedBerezinMatchingExpansion)
    (h : ∀ K hK Q, IsCompact Q →
      ∃ MP C₀ c₀ C₁, 0 < C₀ ∧ 0 < c₀ ∧ 0 < C₁ ∧
        TuneAt K hK Q MP C₀ c₀ C₁ ∧ LastModeAt K hK Q MP C₀ c₀ C₁) :
    HmsosTunedSectorPairLeaf := by
  intro K hK Q hQ
  obtain ⟨MP, C₀, c₀, C₁, hC₀, hc₀, hC₁, htune, hlastMode⟩ := h K hK Q hQ
  have hcomparison := hmsosComparisonAt_of_lastModeAt
    matchingExpansion K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁ hlastMode
  exact ⟨MP, C₀, c₀, C₁, hC₀, hc₀, hC₁, htune,
    hmsosCentralAt_of_comparison ksw K hK Q hQ MP C₀ c₀ C₁ hC₀ hc₀ hC₁ hcomparison⟩

end

end TiltedIsing.Impl.Transfer

end
