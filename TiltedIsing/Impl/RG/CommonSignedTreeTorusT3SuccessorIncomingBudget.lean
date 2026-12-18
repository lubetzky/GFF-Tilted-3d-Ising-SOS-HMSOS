-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdered
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SectorTransfer
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkReserve
import TiltedIsing.Impl.RG.CoefficientRgReferencePretrimChart
import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2EmittedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PreparedMass
import Mathlib.Tactic

/-! # Incoming ordinary norms on the history -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Weak51
open scoped ENNReal

/-- The zero-source sector is the physical prepared input in the
current shell units, with exactly the ordinary engineering norm. -/
theorem ordinarySector_eq_inputNorm (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ) (κ ρ : ℝ)
    (hρ : 0 ≤ ρ) :
    let t := infraredScale (physicalNativeShellChart A).shell k
    let I := PhysicalT2BulkHistory.input A V k
    let f := correctionSectorRow (sourceInput A V K k) (fun i : Fin 0 => i.elim0) κ ρ t
    I.FiniteAt κ ρ t → Summable f ∧ (∑' z, f z) = (I.normAt κ ρ t).toReal := by
  intro t I f hI
  have ht : 0 < t := div_pos A.shell.dStar.property (by positivity)
  have he : f = correctionSectorRow (fun _ => I.value) (fun i : Fin 0 => i.elim0) κ ρ t := by
    funext z
    unfold f correctionSectorRow correctionRelativeSourceMass
    simp only [List.ofFn_zero]
    rfl
  rw [he]
  exact physicalT2_ordinarySector_of_normAt I κ hρ ht hI

/-- Assemble the incoming budget from the two prepared ordinary norms
and the positive sectors. The strict ordinary sector inequality
follows from the strict physical input bound. -/
theorem incomingBudget_of_norms_and_positiveSectors (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ)
    {κ ρ c₁ cΓ η ε x : ℝ} (hρ : 0 ≤ ρ) (hx : 0 < x)
    (hSmall : 2*(c₁/cΓ)*x < 1) :
    let D := physicalNativeShellChart A
    let t := infraredScale D.shell k
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let h := (PhysicalT2BulkHistory.state A V k).1
    (∀ i, ‖(h i).2‖ ≤ η ∧ ‖(h i).1.2.2‖ ≤ ε) →
    (PhysicalT2BulkHistory.normalized A V k).FiniteAt κ ρ t →
    (coefficientRgSampledIntegratedKernel D g H V k).FiniteAt κ ρ t →
    (PhysicalT2BulkHistory.input A V k).normAt κ ρ t < ENNReal.ofReal x →
    (sourceRGSampledSourceFreeInput D g H V k).normAt κ ρ t ≤ ENNReal.ofReal x →
    (∀ m, 0 < m → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow (sourceInput A V K k) typ κ ρ t)) →
    IncomingBudget A V K κ ρ c₁ cΓ η ε k := by
  intro D t g H h hHist hNormalized hIntegrated hInput hSampled hMarked
  obtain ⟨hEmpty, hMass⟩ := ordinarySector_eq_inputNorm A V K k κ ρ hρ
    (hInput.trans ENNReal.ofReal_lt_top)
  refine ⟨hHist, hNormalized, hIntegrated,
    ⟨x, hx.le, hSmall, hInput.le, hSampled, ?_⟩, ?_⟩
  · rw [hMass, ← ENNReal.toReal_ofReal hx.le]
    exact ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hInput
  · intro m typ
    cases m with
    | zero =>
      rw [show typ = (fun i : Fin 0 => i.elim0) from funext fun i => i.elim0]
      exact hEmpty
    | succ m => exact hMarked (m+1) (Nat.succ_pos _) typ

/-- A stronger corrected endpoint norm pays all ordinary budgets and
the reference guard at shell zero. The marked estimate only needs
positive source orders. -/
theorem incomingBudget_zero_of_endpointNorm (c₁ cΓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ κ₀ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₀ → ∀ ρ, 1 ≤ ρ →
      ∀ η ε : ℝ, 0 ≤ η → 0 < ε → ∃ δ > (0 : ℝ),
        ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (K : PosWord → Raw),
          let t := infraredScale (physicalNativeShellChart A).shell 0
          V.normAt (2*κ) (2*ρ) t ≤ ENNReal.ofReal δ →
          (∀ m, 0 < m → ∀ typ : Fin m → Fin 3,
            Summable (correctionSectorRow (sourceInput A V K 0) typ κ ρ t)) →
          IncomingBudget A V K κ ρ c₁ cΓ η ε 0 := by
  obtain ⟨κ₀, hκ₀, hInit⟩ := physicalT2_initialInputs_uniform
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκ₀' ρ hρ η ε hη hε
  obtain ⟨C, hC, hInit⟩ := hInit κ hκ hκ₀' ρ hρ
  let x := cΓ / (4*c₁)
  let δ := min (x/(2*C)) (ε*ρ^4/(24*C))
  have hx : 0 < x := by dsimp [x]; positivity
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hSmall : 2*(c₁/cΓ)*x < 1 := by
    dsimp [x]
    field_simp
    nlinarith only [mul_pos hc₁ hcΓ]
  have hδx : C*δ ≤ x/2 := by
    have h := (le_div_iff₀ (show 0 < 2*C by positivity)).mp (min_le_left (x/(2*C)) (ε*ρ^4/(24*C)))
    linarith
  have hδε : 24*(C*δ) ≤ ε*ρ^4 := by
    have h := (le_div_iff₀ (show 0 < 24*C by positivity)).mp (min_le_right (x/(2*C)) (ε*ρ^4/(24*C)))
    linarith
  refine ⟨δ, hδ, ?_⟩
  intro A V K t hV hMarked
  let D := physicalNativeShellChart A
  let g := PhysicalT2BulkHistory.shells A V
  let H := PhysicalT2BulkHistory.prescription A V
  obtain ⟨hN, hI⟩ := hInit D V g H δ hδ.le rfl hV
  have hFin : V.FiniteAt κ ρ t := hN.trans_lt ENNReal.ofReal_lt_top
  have ht : 0 < t := div_pos A.shell.dStar.property (by positivity)
  have hρ' : 0 < ρ := zero_lt_one.trans_le hρ
  apply incomingBudget_of_norms_and_positiveSectors A V K 0 hρ'.le hx hSmall
  · intro j
    have hQ := hFin.localReadout_quartic_bound hκ.le hρ' ht
    have hNorm := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hN).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC.le hδ.le))
    change ‖(0 : ℂ)‖ ≤ η ∧ ‖(V.localReadout t).quartic‖ ≤ ε
    refine ⟨by simpa only [norm_zero] using hη, ?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < ρ^4 by positivity)
    exact hQ.trans ((mul_le_mul_of_nonneg_left hNorm (by norm_num)).trans
      (hδε.trans_eq (mul_comm _ _)))
  · exact hFin
  · exact hFin
  · rw [show PhysicalT2BulkHistory.input A V 0 = V from physicalT2_firstInput A V _]
    exact hN.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hx).2 (hδx.trans_lt (by linarith)))
  · exact hI.trans (ENNReal.ofReal_le_ofReal (hδx.trans (by linarith)))
  · exact hMarked

/-- The ordinary shell estimate propagates both untrimmed norms from
the two corresponding prepared inputs, with the same divisor. -/
theorem untrimmedNorms_succ_of_incomingBudget (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ)
    {κ ρ c₁ cΓ η ε : ℝ} (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let g := PhysicalT2BulkHistory.shells A V
    let H := PhysicalT2BulkHistory.prescription A V
    let ζ := PhysicalT2BulkHistory.divisor A V k
    let t := infraredScale D.shell (k+1)
    ‖ζ - 1‖ ≤ 1/96 →
    (2*‖ζ‖)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1 →
    SourceRGShellBounds D k κ c₁ cΓ (g k) →
    IncomingBudget A V K κ ρ c₁ cΓ η ε k →
    ∃ x : ℝ, 0 ≤ x ∧ 2*(c₁/cΓ)*x < 1 ∧
      let M := 6 + 4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2
      (PhysicalT2BulkHistory.normalized A V (k+1)).normAt κ ρ t ≤ ENNReal.ofReal (M*x) ∧
      (coefficientRgSampledIntegratedKernel D g H V (k+1)).normAt κ ρ t ≤
        ENNReal.ofReal (M*x) := by
  intro D g H ζ t hζ hReserve hShell hBudget
  obtain ⟨x, hx, hSmall, hInput, hSampled, _⟩ := hBudget.2.2.2.1
  have hStepSmall : (c₁/cΓ)*x ≤ 1 := by linarith only [hSmall]
  refine ⟨x, hx, hSmall, ?_, ?_⟩
  · change ((PhysicalT2BulkHistory.raw A V k).normalize ζ).normAt κ ρ t ≤ _
    rw [PhysicalT2BulkHistory.raw_eq]
    exact physicalT2_normalizedStep_norm_le D g k _ ζ hρ hShell hζ hReserve hx hStepSmall hInput
  · erw [coefficientRgSampledIntegratedKernel_succ D g H V k]
    exact physicalT2_normalizedStep_norm_le D g k _ ζ hρ hShell hζ hReserve hx hStepSmall hSampled

/-- At a positive shell the two ordinary preparations share the
prescribed local polynomial. Each trim spends the incoming
spatial reserve once. -/
theorem preparedNorms_succ_le_of_strongerUntrimmed :
    ∃ κ₀ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₀ → ∃ C > (0 : ℝ),
      ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ)
        (ρ B L : ℝ), 0 ≤ B → 0 ≤ L →
        let D := physicalNativeShellChart A
        let g := PhysicalT2BulkHistory.shells A V
        let H := PhysicalT2BulkHistory.prescription A V
        let j := k+1
        let t := infraredScale D.shell j
        (PhysicalT2BulkHistory.normalized A V j).normAt (Real.sqrt 2*κ) ρ t ≤
          ENNReal.ofReal B →
        (coefficientRgSampledIntegratedKernel D g H V j).normAt (Real.sqrt 2*κ) ρ t ≤
          ENNReal.ofReal B →
        ((H.localCoefficients j).magnitude : ℝ) ≤ L →
        let bound := ENNReal.ofReal (C*B + (6*ρ^2+ρ^4)*L)
        (PhysicalT2BulkHistory.input A V j).normAt κ ρ t ≤ bound ∧
        (sourceRGSampledSourceFreeInput D g H V j).normAt κ ρ t ≤ bound := by
  let physicalT3BudgetReferenceSampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨S, κ₀, hS, hκ₀, hTrim⟩ := JetKernel.trim_normAt_le
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκ₀'
  obtain ⟨M₁, M₂, hM₁, _, hTrim⟩ := hTrim κ hκ hκ₀'
  let C := 6*S*max M₁ M₂
  have hC : 0 < C := by
    have hM := hM₁.trans (le_max_left M₁ M₂)
    unfold C
    positivity
  refine ⟨C, hC, ?_⟩
  intro A V k ρ B L hB hL D g H j t hNative hSampled hLocal
  have ht : 0 < t := div_pos A.shell.dStar.property (by positivity)
  let Loc := JetKernel.localize D.shell.p t (H.localCoefficients j)
  have hLoc : Loc.normAt κ ρ t ≤ ENNReal.ofReal ((6*ρ^2+ρ^4)*L) :=
    (JetKernel.localize_normAt_le D.shell.p κ ρ t ht _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hLocal (by positivity)))
  have hT (J : JetKernel D.shell.p)
      (hJ : J.normAt (Real.sqrt 2*κ) ρ t ≤ ENNReal.ofReal B) :
      (@JetKernel.trim (jetF54SamplingKernel D) _ J D.shell j).normAt κ ρ t ≤
        ENNReal.ofReal (C*B) := by
    have h := hTrim D.shell k (coefficientRgReferenceSampler_valid D j) ρ D.shell.p J
    rw [J.pretrimNorm_eq_normAt_sqrt_two κ ρ (infraredScale D.shell k),
      ← infraredScale_succ, coefficientRgReferenceSampler_trim D J j] at h
    exact (h.trans (mul_le_mul_right hJ _)).trans_eq (ENNReal.ofReal_mul hC.le).symm
  have hPrepared (J : JetKernel D.shell.p)
      (hJ : J.normAt (Real.sqrt 2*κ) ρ t ≤ ENNReal.ofReal B) :
      (Loc.add (@JetKernel.trim (jetF54SamplingKernel D) _ J D.shell j)).normAt κ ρ t ≤
        ENNReal.ofReal (C*B + (6*ρ^2+ρ^4)*L) := by
    refine (JetKernel.add_normAt_le _ _ κ ρ t ht.le).trans ((add_le_add hLoc (hT J hJ)).trans_eq ?_)
    rw [add_comm, ENNReal.ofReal_add (mul_nonneg hC.le hB) (by positivity)]
  constructor
  · rw [show PhysicalT2BulkHistory.input A V j = _ from PhysicalT2BulkHistory.input_succ A V k]
    exact hPrepared _ hNative
  · erw [sourceRGSampledSourceFreeInput_eq_add_trim D g H V j]
    exact hPrepared _ hSampled

/-- The incoming quantitative budget pays the joint weighted
outgoing ordered mass at the reduced degree radius. -/
theorem orderedSector_summable_of_incomingBudget (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ)
    {κ ρ c₁ cΓ cP η ε : ℝ} (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hGram : Real.sqrt cΓ / ρ ≤ 1/8) :
    let D := physicalNativeShellChart A
    let t := infraredScale D.shell k
    let u := (PhysicalT2BulkHistory.state A V k).1
    let g := (physicalKernelChart A false).pair u
    let U := sourceInput A V K k
    SourceMergerRowBounds (sourceRGRescaledPairing g t) κ t c₁ cΓ cP →
    PhysicalT2SourceCovariant A.shell.p U →
    IncomingBudget A V K κ ρ c₁ cΓ η ε k →
    ∀ m (typ : Fin m → Fin 3),
      Summable (correctionSectorRow (orderedField g U) typ κ (ρ/4) t) := by
  intro D t u g U G hCov hBudget m typ
  obtain ⟨⟨x, _, hSmall, _, _, hOrdinary⟩, hSectors⟩ := hBudget.2.2.2
  have hMass := (physicalT2_emittedEnvelope_mass_of_sectors G hc₁ hcΓ hρ hGram hSmall
    U hCov.norm_translate (fun _ => hSectors _) hOrdinary typ).1
  exact (physicalT2_orderedField_mass_of_envelope G hρ (by positivity) U U
    hCov.norm_translate (fun typ => hSectors _ typ) (fun _ _ _ _ => le_rfl) typ hMass).2.1

/-- The sourced preparation keeps all positive sectors summable
after halving the degree radius. The mass is used for the
singleton bilinear. -/
theorem positiveSectors_succ_of_orderedMass (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let u := (PhysicalT2BulkHistory.state A V k).1
    let U := sourceInput A V K k
    let W := orderedField ((physicalKernelChart A false).pair u) U
    let s := infraredScale D.shell k
    let t := infraredScale D.shell (k+1)
    let ζ := PhysicalT2BulkHistory.divisor A V k
    (∀ B : SourceBilinearKernel, sourceBilinearMass κ s B < ⊤ →
      sourceBilinearMass κ t (sourceBilinearF54Remainder D (k+1) B) < ⊤) →
    1/2 ≤ ‖ζ‖ →
    PhysicalT2SourceCovariant A.shell.p U →
    (∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow W typ κ ρ s)) →
    ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow (sourceInput A V K (k+1)) typ κ (ρ/2) t) := by
  intro D u U W s t ζ hF54 hζ hCov hW m hm typ
  have hs : 0 < s := div_pos A.shell.dStar.property (by positivity)
  have ht : t = s/2 := infraredScale_succ D.shell _
  let C := physicalKernelChart A false
  let Knext := sourceInput A V K (k+1)
  let L (w : SourceWord) := sourceRGRawNormalize ζ (W w)
  have hL : Summable (correctionSectorRow L typ κ (ρ/2) t) := by
    rw [ht]
    exact (physicalT2_sector_normalize_halfScale W typ hκ hρ hs ζ hζ (hW typ)).1
  have hCarry (e : CoefficientRgEdge) (f : CoefficientRgEdge) (es : SourceWord) :
      Knext (e::f::es) = L (e::f::es) :=
    sourceInput_succ_cons A V K k e (f::es)
  by_cases hm1 : m = 1
  · subst m
    let e : CoefficientRgEdge := (0, typ 0)
    have htyp : typ = fun _ => e.2 := funext fun i => congrArg typ (Subsingleton.elim i 0)
    have hB : sourceBilinearMass κ s (bilinear e (W [e])) < ⊤ := by
      apply (physicalT2_bilinearMass_iff_sector (hCov.orderedField _) (typ 0) κ hρ hs).mpr
      rw [← htyp]
      exact ((summable_sigma_of_nonneg (physicalT2_sectorRow_nonneg W typ hρ.le hs)).mp
        (hW typ)).1 0
    have hR : sourceBilinearMass κ t (bilinear e (C.sourceR (k+1) e (W [e]))) < ⊤ := by
      rw [show bilinear e (C.sourceR (k+1) e (W [e])) =
        sourceBilinearF54Remainder D (k+1) (bilinear e (W [e])) from physicalT2_sourceRemainder A k e _]
      exact hF54 _ hB
    have hBi : sourceBilinearMass κ t (bilinear e (Knext [e])) < ⊤ := by
      rw [show Knext [e] = _ from sourceInput_succ_cons A V K k e []]
      exact physicalT2_bilinear_add e _ _ _ _
        (physicalT2_bilinear_normalize e _ ζ _ _ hR) (physicalT2_localMass_finite e _ κ)
    have ht' : 0 < t := ht.symm ▸ half_pos hs
    have hz := (physicalT2_bilinearMass_iff_sector
      (sourceInput_covariant_succ A V K k hCov) (typ 0) κ (by positivity : 0 < ρ/2) ht').mp hBi
    rw [← htyp] at hz
    refine physicalT2_sector_ignore_two typ κ (by positivity) ht' Knext L ?_ hz hL
    intro w hlen n hn a x
    cases w with
    | nil => simp at hlen
    | cons e' es =>
      cases es with
      | nil =>
        have hne : n+2 ≠ 2 := by omega
        rw [show Knext [e'] = _ from sourceInput_succ_cons A V K k e' []]
        simp only [KernelChart.sourceR, sourceLocal, liftBilinear, sourceRGRawSector,
          dite_eq_right hne, sourceRGRawNormalize, sourceRGRawAdd, sourceRGRawSub, sub_self,
          add_zero, L]
        rfl
      | cons f fs => rw [hCarry]
  · rw [physicalT2_sector_replace_positive typ κ (ρ/2) t Knext L]
    · exact hL
    · intro w hlen
      cases w with
      | nil => simp at hlen; omega
      | cons e es =>
        cases es with
        | nil => simp at hlen; exact (hm1 hlen.symm).elim
        | cons f fs => exact hCarry e f fs

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
