-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumAllWordCorrectionProfiles
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootSeries
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionRootSeries
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeRadius
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldNativeCorrectedBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeCarryBudget
import Mathlib.Tactic

/-! # Quantitative sectors of the expanded UV-corrected coefficient -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Weak51
open scoped ENNReal NNReal

private noncomputable def expandedCorrectionBranchProfileEquiv :
    (Σ r : ℕ, JetKernelOneStepColorDatum (r+2)) ≃
      (Σ u : (Σ r : ℕ, Fin (r+2) → ℕ), CorrectionDatumProfile u.1 u.2) where
  toFun u :=
    let e := correctionBranchingDatumEquiv u.1 u.2
    ⟨⟨u.1,e.1⟩,e.2⟩
  invFun u := ⟨u.1.1,(correctionBranchingDatumEquiv u.1.1).symm ⟨u.1.2,u.2⟩⟩
  left_inv u := by
    rcases u with ⟨r,d⟩
    exact congrArg (fun x => (⟨r,x⟩ : Σ r : ℕ, JetKernelOneStepColorDatum (r+2)))
      ((correctionBranchingDatumEquiv r).symm_apply_apply d)
  right_inv u := by
    rcases u with ⟨⟨r,d⟩,v⟩
    exact congrArg (fun u : Σ d, CorrectionDatumProfile r d =>
      (⟨⟨r,u.1⟩,u.2⟩ : Σ u : (Σ r : ℕ, Fin (r+2) → ℕ), CorrectionDatumProfile u.1 u.2))
      ((correctionBranchingDatumEquiv r).apply_symm_apply ⟨d,v⟩)

private theorem allWord_correctionThreeParts {I J : Type} (c : ℝ)
    (u : I → ℝ) (b : J → ℝ) (hu : Summable u) (hb : Summable b) :
    (∑' i : Unit ⊕ (I ⊕ J), Sum.elim (fun _ => c) (Sum.elim u b) i) =
      c + ((∑' i, u i) + ∑' i, b i) := by
  let f : Unit → ℝ := fun _ => c
  let g : I ⊕ J → ℝ := Sum.elim u b
  have hf : Summable f := Summable.of_finite
  have hg : Summable g := Summable.sum g hu hb
  change (∑' i, Sum.elim f g i) = _
  calc
    _ = (∑' i, f i) + ∑' i, g i := Summable.tsum_sum (f := Sum.elim f g) hf hg
    _ = _ := by
      have hUnit : (∑' i, f i) = c := by rw [tsum_fintype]; simp [f]
      rw [hUnit,Summable.tsum_sum (f := g) hu hb]
      rfl

/-- Combine the numerical carry, unary and branching bounds on the
actual corrected marked endpoint. Constants in the caps precede the
chart; only the labelled colour and retained choices vary with it. -/
theorem vacuumPlanar_expandedCorrectionSector_mass_le_of_commonCaps
    [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ c : {x : ℝ // 0 < x}) (ρm : ℝ≥0) (hρm : 0 < ρm)
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (B : ℝ≥0∞) (hB : B < ⊤)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c ρm ≤ B)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hU : V.FiniteAt κ ρ (infraredScale O.shell 0))
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤) (hmax : B ≤ Bmax)
    {sMin dMax : ℝ} (hsMin : 0 < sMin) (hdMax₀ : 0 ≤ dMax) (hdMax : dMax < 1)
    {R X q τmax : ℝ} (hR : 0 < R) (hRσ : R / (ρm : ℝ) < 1)
    (hX : 0 ≤ X) (hq₀ : 0 ≤ q) (hq : q < 1) :
    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let ratio := Cint / Cgram
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    sMin ≤ s → 2 * ρ * Real.sqrt s / min 1 c.val ≤ dMax →
    τ ≤ τmax → ratio * X / 2 ≤ q →
    (V.normAt κ ρ s).toReal + (4 * B.toReal * (s ^ 2)⁻¹) *
      ((2 * ρ * Real.sqrt s / min 1 c.val)^2 * (1 - 2 * ρ * Real.sqrt s / min 1 c.val)⁻¹) *
      ((R / (ρm : ℝ)) * (1 - R / (ρm : ℝ))⁻¹) ≤ X →
    ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      let U : SourceWord → Raw := fun e => match e with
        | [] => V.value
        | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
      let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
      let corrected := correctionSectorRow (vacuumPlanarCorrectedCoefficientEnvelope g U) typ κ ρ (s/2)
      let carry := (16 * Bmax.toReal * (sMin^2)⁻¹ * ((ρm : ℝ)⁻¹)^m) * (dMax^2 / (1-dMax))
      Summable corrected ∧ (∑' z, corrected z) ≤
        carry + (500*τmax^2*X) / R^m + (2*X*q/(1-q)) / R^m := by
  intro s a τ ratio ha hbranch hs hDegree hτcap hRatio hXsum m hm typ U g corrected carry
  obtain ⟨hCarry,hCarryCap⟩ := physicalUVCorrection_carrySector_mass_le_of_commonCaps
    hsMin hdMax₀ hdMax Bmax hBmax c ρm hρm O V w a₀ G.kappa_nonneg hρ hs hs₁
    hScale hU (hMarked.trans hmax) hDegree hm typ
  obtain ⟨hSelf,hSelfCap,hBranch,hBranchCap⟩ := vacuumPlanar_expandedRetainedMass_le_of_commonCaps
    O V a₀ c ρm hρm w hw B hB hMarked hρ G hpoint hScale hs₁ hU
    hR hRσ hX hq₀ hq ha hbranch (hDegree.trans_lt hdMax) hτcap hRatio hXsum typ
  let e := correctionBranchingDatumEquiv
  let A (r : ℕ) (d : JetKernelOneStepColorDatum (r+1)) :=
    vacuumPlanarExpandedAllocatedDatumMass O V w κ ρ d typ
  let self (d : ℕ) :=
    ∑ v : SelfFiber d, A 0 (JetKernelOneStepCanonicalSelfIndex.datum ⟨d,v⟩)
  have hSelfLe (d : ℕ) : self d ≤
      ∑ k ∈ Finset.range (d+1), physicalUVCorrectionRetainedMass O V w κ ρ
        (fun _ : Fin 1 => d) (fun _ => d-k) typ := by
    unfold self
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (Finset.range (d+1))]
    apply Finset.sum_le_sum
    intro v _
    rw [Fintype.sum_sigma]
    exact vacuumPlanar_expandedAllocatedDatumMass_sum_le_of_outerBudgets
      O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU
      (fun _ : Fin 1 => d) (fun _ => d-v.val) typ
  let branch (u : Σ r : ℕ, Fin (r+2) → ℕ) :=
    ∑ v : CorrectionDatumProfile u.1 u.2, A (u.1+1) ((e u.1).symm ⟨u.2,v⟩)
  have hBranchLe (u : Σ r : ℕ, Fin (r+2) → ℕ) : branch u ≤
      ∑ v ∈ jetKernelOneStepRetainedBox u.2, physicalUVCorrectionRetainedMass O V w κ ρ u.2 v typ := by
    rcases u with ⟨r,d⟩
    dsimp only [branch]
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort (jetKernelOneStepRetainedBox d)]
    apply Finset.sum_le_sum
    intro v _
    rw [Fintype.sum_sigma]
    exact vacuumPlanar_expandedAllocatedDatumMass_sum_le_of_outerBudgets
      O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d v.val typ
  have hA (r : ℕ) (d : JetKernelOneStepColorDatum (r+1)) : 0 ≤ A r d :=
    vacuumPlanarExpandedAllocatedDatumMass_nonneg O V w κ hρ.le d typ
  have hSelfS : Summable self := hSelf.of_nonneg_of_le
    (fun _ => Finset.sum_nonneg fun _ _ => hA 0 _) hSelfLe
  have hBranchS : Summable branch := hBranch.of_nonneg_of_le
    (fun u => Finset.sum_nonneg fun _ _ => hA (u.1+1) _) hBranchLe
  let E := expandedCorrectionBranchProfileEquiv
  let urow (i : JetKernelOneStepCanonicalSelfIndex) := A 0 i.datum
  let brow (i : Σ r : ℕ, JetKernelOneStepColorDatum (r+2)) := A (i.1+1) i.2
  have hUnn (i : JetKernelOneStepCanonicalSelfIndex) : 0 ≤ urow i := hA 0 i.datum
  have hUs : Summable urow := (summable_sigma_of_nonneg hUnn).mpr
    ⟨fun _ => Summable.of_finite, hSelfS.congr (fun d => by rw [tsum_fintype] <;> rfl)⟩
  have hBnn (i : Σ u : (Σ r : ℕ, Fin (r+2) → ℕ), CorrectionDatumProfile u.1 u.2) :
      0 ≤ (brow ∘ E.symm) i := hA (i.1.1+1) _
  have hBs : Summable brow := E.symm.summable_iff.mp <|
    (summable_sigma_of_nonneg hBnn).mpr
      ⟨fun _ => Summable.of_finite, hBranchS.congr (fun u => by rw [tsum_fintype] <;> rfl)⟩
  have hUc : (∑' i, urow i) ≤ (500*τmax^2*X) / R^m := by
    calc
      _ = ∑' d, ∑' v : SelfFiber d, urow ⟨d,v⟩ := hUs.tsum_sigma
      _ = ∑' d, self d := tsum_congr (fun d => by rw [tsum_fintype] <;> rfl)
      _ ≤ _ := (hSelfS.tsum_le_tsum hSelfLe hSelf).trans hSelfCap
  have hBc : (∑' i, brow i) ≤ (2*X*q/(1-q)) / R^m := by
    have h : Summable (brow ∘ E.symm) := E.symm.summable_iff.mpr hBs
    calc
      _ = ∑' i, (brow ∘ E.symm) i := (E.symm.tsum_eq brow).symm
      _ = ∑' u, ∑' v, (brow ∘ E.symm) ⟨u,v⟩ := h.tsum_sigma
      _ = ∑' u, branch u := tsum_congr (fun u => by rw [tsum_fintype] <;> rfl)
      _ ≤ _ := (hBranchS.tsum_le_tsum hBranchLe hBranch).trans hBranchCap
  have hs₀ : 0 < s/2 := half_pos G.scale_pos
  have hDatum (r : ℕ) (d : JetKernelOneStepColorDatum (r+1)) :=
    vacuumPlanar_expandedAllocatedDatumRow_summable_of_outerBudgets
      O V w hw a₀ c ρm hρm B hB hMarked hρ G hpoint hScale hs₁ hU d typ
  have hRoots := vacuumPlanar_correctionSectorRoots_summable_of_datumSums
    O V w κ hρ typ hCarry hDatum hUs hBs
  obtain ⟨hS,hEq⟩ := vacuumPlanar_correctionSector_summable_of_expandedRoots
    g U typ κ hρ.le hs₀ hRoots
  refine ⟨hS,hEq.trans_le ?_⟩
  let Z := Σ n, CorrectionPositiveWord n m
  let row (i : OrderedFieldRoot) (z : Z) := vacuumPlanarCorrectionSectorRoot g U typ κ ρ (s/2) z i
  have hSwap : Summable (fun u : OrderedFieldRoot × Z => row u.1 u.2) := hRoots.prod_symm
  have hD (r : ℕ) (d : JetKernelOneStepColorDatum (r+1)) :=
    vacuumPlanar_expandedDatum_allDegree O V w κ hρ.le d typ (hDatum r d)
  have hE (r : ℕ) (d : JetKernelOneStepColorDatum (r+1)) (z : Z) :
      correctionSectorRow (fun e n a x => (vacuumPlanarAllocatedCorrectionEnvelope g d U e n a x : ℂ))
        typ κ ρ (s/2) z =
      ((ρ ^ (z.1+2) * (s/2) ^ (((z.1+2 : ℕ) : ℝ)/2-2)) * correctionRetainedWordWeight κ (s/2) z.2) *
        vacuumPlanarAllocatedCorrectionEnvelope g d U
          (List.ofFn fun j => (selectedPatchFourierCoord (z.2.2 j),typ j))
          (z.1+2) (Prod.fst ∘ z.2.1.val) (Prod.snd ∘ z.2.1.val) := by
    unfold correctionSectorRow correctionRelativeSourceMass
    dsimp only
    rw [Complex.norm_real, Real.norm_of_nonneg (by unfold vacuumPlanarAllocatedCorrectionEnvelope; positivity),
      ← mul_assoc]
  let f : OrderedFieldRoot → ℝ :=
    Sum.elim (fun _ => ∑' z, correctionSectorRow U typ κ ρ (s/2) z) (Sum.elim urow brow)
  have hf (i : OrderedFieldRoot) : (∑' z, row i z) = f i := by
    rcases i with i | (i | i)
    · exact tsum_congr fun _ => mul_assoc _ _ _
    · exact (tsum_congr fun z => (hE 0 i.datum z).symm).trans (hD 0 i.datum).2
    · exact (tsum_congr fun z => (hE (i.1+1) i.2 z).symm).trans (hD (i.1+1) i.2).2
  calc
    _ = ∑' z : OrderedFieldRoot × Z, row z.1 z.2 :=
      ((Equiv.prodComm OrderedFieldRoot Z).tsum_eq (fun z : Z × OrderedFieldRoot => row z.2 z.1)).symm
    _ = ∑' i, f i := hSwap.tsum_prod.trans (tsum_congr hf)
    _ = (∑' z, correctionSectorRow U typ κ ρ (s/2) z) +
        ((∑' i, urow i) + ∑' i, brow i) :=
      allWord_correctionThreeParts _ urow brow hUs hBs
    _ ≤ _ := (add_le_add hCarryCap (add_le_add hUc hBc)).trans_eq (add_assoc _ _ _).symm

/-- The numerical outer caps give geometric sector bounds before the
moving chart and source length are supplied. The bound sums the
expanded carry and both contracted parts of the corrected input. -/
theorem vacuumPlanar_expandedCorrectionSector_geometric_of_outerCaps
    {sMin dMax x₀ lam τmax : ℝ}
    (hsMin : 0 < sMin) (hdMax₀ : 0 ≤ dMax) (hdMax : dMax < 1) (hx₀ : 0 ≤ x₀)
    (hlam : 0 ≤ lam) (hτmax : 0 ≤ τmax) (hsmall : lam*x₀ ≤ 1/4)
    (Bmax : ℝ≥0∞) (hBmax : Bmax < ⊤)
    (c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ) :
    ∃ A L : ℝ, 0 < A ∧ 0 < L ∧
    ∀ [LinearOrder FieldOccurrence]
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a₀ : {x : ℝ // 0 < x})
    (w : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (hw : ∀ d S m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) = w S m)
    (hMarked : firstBulkSourceMarkedNorm w a₀ c σ ≤ Bmax)
    {κ ρ Cint Cgram Cpoint : ℝ} (hρ : 0 < ρ)
    (G : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ
      (infraredScale O.shell 0) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × Pt,
      ‖(sourceRGShellPairing O (movingNativeCorrectionSymbol O)).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2 - b.2) ≤
        Cpoint * (infraredScale O.shell 0) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hScale : κ * Real.sqrt (infraredScale O.shell 0) ≤ a₀.val)
    (hs₁ : infraredScale O.shell 0 ≤ 1)
    (hNorm : V.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x₀),

    let s := infraredScale O.shell 0
    let a := 1 / Real.sqrt 2
    let τ := Real.sqrt Cgram / ρ
    let ratio := Cint / Cgram
    a + τ ≤ 4/5 → a + 4*τ ≤ 1 →
    sMin ≤ s → 2 * ρ * Real.sqrt s / min 1 c.val ≤ dMax →
    τ ≤ τmax → ratio ≤ lam →
    ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      let U : SourceWord → Raw := fun e => match e with
        | [] => V.value
        | b :: bs => firstStepOrderedSourceEndpoint w O.shell.p (b,bs)
      let g := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
      let row := correctionSectorRow (vacuumPlanarCorrectedCoefficientEnvelope g U) typ κ ρ (s/2)
      Summable row ∧ (∑' z, row z) ≤ A * L^m := by
  let K := (4*Bmax.toReal*(sMin^2)⁻¹) * (dMax^2 * (1-dMax)⁻¹)
  have hK : 0 ≤ K := by dsimp only [K]; positivity [sub_pos.mpr hdMax]
  obtain ⟨R,X,hR,hRσ,hX,hBudget⟩ := vacuumCorrection_commonSourceRadius_of_caps
    (σ := (σ : ℝ)) (by exact_mod_cast hσ) hx₀ hlam hK hsmall
  let L := max (σ : ℝ)⁻¹ R⁻¹
  have hsigma : 0 < (σ : ℝ) := by exact_mod_cast hσ
  have hL : 0 < L := (inv_pos.mpr hsigma).trans_le (le_max_left _ _)
  let c₁ := (16 * Bmax.toReal * (sMin^2)⁻¹) * (dMax^2 / (1-dMax))
  let c₂ := 500*τmax^2*X
  let c₃ := 2*X*(3/4)/(1-3/4)
  have hc₁ : 0 ≤ c₁ := by unfold c₁; positivity [sub_pos.mpr hdMax]
  have hc₂ : 0 ≤ c₂ := by unfold c₂; positivity
  have hc₃ : 0 ≤ c₃ := by unfold c₃; positivity
  refine ⟨1+c₁+c₂+c₃,L,by positivity,hL,?_⟩
  intro inst O V a₀ w hw hMarked κ ρ Cint Cgram Cpoint hρ G hpoint hScale hs₁
    hNorm s a τ ratio ha hbranch hs hDegree hτcap hRatio m hm typ U g row
  have hUF : V.FiniteAt κ ρ s := hNorm.trans_lt ENNReal.ofReal_lt_top
  let d := 2*ρ*Real.sqrt s / min 1 c.val
  have hd : 0 ≤ d := div_nonneg (by positivity) (le_min zero_le_one c.property.le)
  let A := (4 * Bmax.toReal * (s^2)⁻¹) * (d^2 * (1-d)⁻¹)
  have hA : A ≤ K := by
    have hsInv : (s^2)⁻¹ ≤ (sMin^2)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (pow_pos hsMin 2)
        (pow_le_pow_left₀ hsMin.le hs 2)
    have hdInv : (1-d)⁻¹ ≤ (1-dMax)⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hdMax)
        (sub_le_sub_left hDegree 1)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsInv (by positivity))
      (mul_le_mul (pow_le_pow_left₀ hd hDegree 2) hdInv
        (by positivity [sub_pos.mpr (hDegree.trans_lt hdMax)]) (by positivity))
      (by positivity [sub_pos.mpr (hDegree.trans_lt hdMax)]) (by positivity)
  have hNorm' : (V.normAt κ ρ s).toReal ≤ x₀ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hNorm).trans_eq (ENNReal.toReal_ofReal hx₀)
  obtain ⟨hXsum,hq⟩ := hBudget _ _ ratio hNorm' hA hRatio
  have h := vacuumPlanar_expandedCorrectionSector_mass_le_of_commonCaps O V a₀ c σ hσ w hw
    Bmax hBmax hMarked hρ G hpoint hScale hs₁ hUF Bmax hBmax le_rfl
    hsMin hdMax₀ hdMax hR hRσ hX.le (by norm_num : (0 : ℝ) ≤ 3/4)
    (by norm_num : (3/4 : ℝ) < 1) ha hbranch hs hDegree hτcap hq (by simpa only [A, d, mul_assoc] using hXsum) hm typ
  refine ⟨h.1,h.2.trans ?_⟩
  have hsPow := pow_le_pow_left₀ (inv_nonneg.mpr hsigma.le) (le_max_left (σ : ℝ)⁻¹ R⁻¹) m
  have hRPow := pow_le_pow_left₀ (inv_nonneg.mpr hR.le) (le_max_right (σ : ℝ)⁻¹ R⁻¹) m
  calc
    _ = c₁ * (σ : ℝ)⁻¹^m + c₂ * R⁻¹^m + c₃ * R⁻¹^m := by
      simp only [c₁,c₂,c₃,div_eq_mul_inv,inv_pow]
      ring
    _ ≤ c₁ * L^m + c₂ * L^m + c₃ * L^m :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsPow hc₁)
        (mul_le_mul_of_nonneg_left hRPow hc₂)) (mul_le_mul_of_nonneg_left hRPow hc₃)
    _ ≤ _ := by
      rw [show (1+c₁+c₂+c₃) * L^m = L^m + (c₁*L^m+c₂*L^m+c₃*L^m) by ring]
      exact le_add_of_nonneg_left (pow_nonneg hL.le _)

end TiltedIsing.Impl.RG.Packet3

