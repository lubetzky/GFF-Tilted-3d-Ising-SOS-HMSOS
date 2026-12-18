-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalRoots
import TiltedIsing.Impl.RG.RouteBCalibrationPreparedAtPrices
import TiltedIsing.Impl.RG.RouteBCalibrationUnscaledSectors
import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceZeroBudget
import TiltedIsing.Impl.RG.RouteBCalibrationPhysicalEndpoint
import TiltedIsing.Impl.RG.RouteBProjectedPrefixSourcePrice
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAdmissible
import TiltedIsing.Impl.RG.SelectedPairSourceTranslation

/-! # Absolute higher sectors at the physical Item 5 prices -/

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal NNReal

private theorem physicalHigherSectors_of_uniformItem5Admission
    {c₁ cΓ κ₀ ρ Cend Cz Cs Ujet : ℝ} (h₁ : 0 < c₁) (hΓ : 0 < cΓ)
    (hκ₀ : 0 < κ₀) (hρ : 0 < ρ) (hE : 0 < Cend) (hz : 0 ≤ Cz) (hs : 0 < Cs)
    (hUjet : 0 ≤ Ujet) :
    let H := packet8RouteBItem5CostAndFiniteUnitAt_withDegree_of_uniformUnitJet
      h₁ hΓ hκ₀ hρ hE hz hs hUjet
    let k := H.choose
    let b := 2 * H.choose_spec.choose_spec.choose_spec.choose
    let ε := H.choose_spec.choose_spec.choose_spec.choose_spec.choose

    ∀ {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} (T : Packet8NativeTrajectoryAt hb hx w d),
      let D := physicalKernelChart (movingNativeChart T.outer) false
      let X := packet8NativeRunYPhysical T
      let Y := X.withoutLocalMass
      (∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖) ≤ Ujet →
      ∀ (hT : T.IsMatched) {a c K₀ : P188.Pos} {σ : ℝ≥0},
      P188.Corrected T a c K₀ σ → 0 < σ →
      ∀ (C : JetFlowConstants) {B M K cPlanar Cp q : ℝ},
      0 < cPlanar → 50 * Real.sqrt cPlanar ≤ C.ρ → cPlanar ≤ cΓ →
      0 ≤ M * d → M * d < q → 2 * (C.c₁ / cPlanar) * q < 1 →
      Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp  →
      infraredScale T.native.shell 0 ≤ 1 →
      12 * k * Real.sqrt (infraredScale T.native.shell 0) ≤ a.val →
      b * Real.sqrt (infraredScale T.native.shell 0) ≤ c.val →
      ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ ε →
      (∀ j, X.withoutSources.Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j) →
      ∃ κSrc bSrc : ℝ, 0 ≤ κSrc ∧ 8 * Real.sqrt cPlanar ≤ bSrc ∧
        ∀ j, ∀ W ∈ ({X,Y} : Set _), ∀ l : ℕ, 2 ≤ l → ∀ col : Fin l → Fin 3,
          Summable (correctionSectorRow (W.toPrimitive.sourcePrepared j) col κSrc bSrc
            (infraredScale T.native.shell j)) := by
  intro H k b ε
  obtain ⟨hk,_,hbHalf,κSrc,bSrc,hκSrc,hbSrc,hInput⟩ :=
    packet9RouteB_higherPrepared_at_uniformItem5Prices h₁ hΓ hκ₀ hρ hE hz hs hUjet
  have hb : 0 < b := (by norm_num : (0 : ℝ) < 2 * 1).trans_le
    (mul_le_mul_of_nonneg_left hbHalf (by norm_num))
  intro F β x y d hbβ hx w T D X Y hJet hT a c K₀ σ hCorr hσ C B M K cPlanar Cp q
    hPlanar hDegree hGram hMd hSize hSmall hFlow hScale ha hc δ hδ hδε hOrd
  have hbFloor : 8 * Real.sqrt cPlanar ≤ bSrc :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGram) (by norm_num)).trans hbSrc
  refine ⟨κSrc,bSrc,hκSrc.le,hbFloor,?_⟩
  intro j W hW l hl typ
  obtain ⟨r₀,hr₀,hEndpoint⟩ := packet9RouteBProjected_allOrderEndpointMass_of_corrected
    T hCorr hσ hk.le hb hρ hE hScale ha hc
  obtain ⟨Bcontact,hContactNonneg,hContact⟩ := packet8RouteBPhysical_sourcePrice_through_depth T j
  let ell := min r₀ (Cs / (Bcontact + 1))
  have hell : 0 < ell := lt_min hr₀ (div_pos hs (by positivity))
  have hScaledContact : ell * Bcontact ≤ Cs := by
    have h := (le_div_iff₀ (by positivity : 0 < Bcontact + 1)).mp
      (min_le_right r₀ (Cs / (Bcontact + 1)))
    linarith only [h, hell]
  have hCov : PhysicalT2SourceCovariant T.outer.shell.p T.correctedSource :=
    fun shift e n legs positions =>
      packet8NativeCorrectedSource_translate_intrinsic T e n legs positions shift
  obtain ⟨_,hLaw,hSym,hTranslate⟩ := packet8NativeRunY_initialAdmissibilityLaws_of_P188_and_covariant
    T a.property c.property K₀.property hCorr hCov
  obtain ⟨hZero,hPrice,_,_,_,_,hTable⟩ := hOrd j
  have hWData : W.initial = X.initial ∧
      (∀ t ≤ j, ∀ e v u, ‖W.source t e v u‖ ≤ Bcontact) ∧ W.history = X.history ∧
      W.ordinary = X.ordinary ∧ W.outgoing = X.outgoing ∧ W.oldPair = X.oldPair := by
    rcases (show W = X ∨ W = Y by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hW) with rfl | rfl
    · exact ⟨rfl,hContact,rfl,rfl,rfl,rfl⟩
    · refine ⟨rfl,?_,rfl,rfl,rfl,rfl⟩
      intro t ht e v u
      by_cases he : v = u
      · subst u
        rw [Item5PrescribedExpansion.withoutLocalMass_source_diag]
        exact hContact t ht e v v
      · rw [Item5PrescribedExpansion.withoutLocalMass_source_of_ne X t e he, norm_zero]
        exact hContactNonneg
  have hAdm : (W.routeBAllOrderScale ell).Admissible k b ρ Cend Cz Cs c₁ cΓ 1 δ 0 j := by
    obtain ⟨hLaw',hSym',hTranslate'⟩ := W.routeBAllOrderScale_initial_laws ell
      (hWData.1.symm ▸ hLaw) (hWData.1.symm ▸ hSym) (hWData.1.symm ▸ hTranslate)
    refine ⟨?_,?_,hLaw',hSym',hTranslate',?_,?_⟩
    · change (W.history 0).2 = 0
      rw [hWData.2.2.1]
      exact hZero
    · change wickJoinedNormAt W.ordinary k b (infraredScale D.shell 0) ≤ _
      rw [hWData.2.2.2.1]
      exact hPrice
    · have hInitial : (W.routeBAllOrderScale ell).initial = (Y.routeBAllOrderScale ell).initial := by
        funext e n a x
        change (ell : ℂ) ^ (e.2.length+1) * W.initial e n a x =
          (ell : ℂ) ^ (e.2.length+1) * X.initial e n a x
        rw [hWData.1]
      rw [hInitial]
      exact hEndpoint ell hell (min_le_left ..)
    · intro t ht
      obtain ⟨hQ,hZ,hOut,_,hPair⟩ := hTable t ht
      refine ⟨?_,?_,?_,?_,?_⟩
      · change ‖(W.history t).1‖ ≤ δ
        rw [hWData.2.2.1]
        exact hQ
      · change ‖(W.history t).2‖ ≤ _
        rw [hWData.2.2.1]
        exact hZ
      · change ‖W.outgoing t‖ ≤ _
        rw [hWData.2.2.2.2.1]
        exact hOut
      · intro e v u
        change ‖(ell : ℂ) * W.source t e v u‖ ≤ Cs * (2 : ℝ) ^ (0 * (t : ℝ))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hell, zero_mul,
          Real.rpow_zero, mul_one]
        exact (mul_le_mul_of_nonneg_left (hWData.2.1 t ht e v u) hell.le).trans hScaledContact
      · change D.item5ShellControl t (W.oldPair t) k c₁ cΓ 1
        rw [hWData.2.2.2.2.2]
        exact hPair
  have hs₀ : 0 < infraredScale T.native.shell j :=
    div_pos T.native.shell.dStar.property (by positivity)
  have hbPos : 0 < bSrc := (mul_pos (by norm_num) (Real.sqrt_pos_of_pos hΓ)).trans_le hbSrc
  obtain ⟨r,rfl⟩ : ∃ r, l = r + 1 := ⟨l-1, by omega⟩
  have hInvW : ‖(1 + ((W.routeBAllOrderScale ell).history j).2)⁻¹‖ ≤ 2 := by
    change ‖(1 + (W.history j).2)⁻¹‖ ≤ 2
    have hRatio : (X.history j).2 = (T.normalization.z j : ℂ) := T.nativeState_ratio_eq hT j
    rw [hWData.2.2.1, hRatio]
    have hTri := norm_sub_norm_le (1 : ℂ) (-(T.normalization.z j : ℂ))
    rw [norm_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] at hTri
    have hLower : (1 / 2 : ℝ) ≤ ‖1 + (T.normalization.z j : ℂ)‖ := by
      linarith only [hTri, hFlow.2.2.1 j]
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hLower)]
    linarith only [hLower]
  obtain ⟨cap,hCap,hEnv⟩ :=
    hInput (movingNativeChart T.outer) hJet (W.routeBAllOrderScale ell)
      hδ hδε hAdm hInvW r (by omega)
  apply W.correctionSector_summable_of_allOrderScale (Complex.ofReal_ne_zero.mpr hell.ne') j typ
  exact routeB_correctionSector_summable_of_relativeSourceEnvelope _ hκSrc.le hbPos.le hs₀ r typ hCap hEnv

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
