-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCompensatingChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartNorm
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBalance
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import TiltedIsing.Impl.Transfer.WitnessGridChartExteriorReadout
public import TiltedIsing.Impl.RG.BulkFirstStepDualGaussian
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSignedWords
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAnchoredRows
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteGrouping
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletChartSeries
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveJet
import Mathlib.Tactic

/-! # Signed ultraviolet readout at the original character -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge Dimers
open scoped Classical ENNReal FirstSourceGaussianBanach

/-- Encode the positive-degree part of the actual ultraviolet logarithm
in the signed shell chart at the original character (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def LastModeMovingCoordinates.ultravioletSignedSameGridChart
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin 2 → ℝ × ℝ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    FiniteVolumeJetChart (torusFirstStepModePeriodLattice T) :=
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
  let b j := !(out j).2
  let x j := torusFirstStepModeQuotientEquiv T (out j).1
  let W := ∑' j, S.ultravioletSiteLog β ξ hT cut r out j
  let coeff (U : Finset (Fin (2 * d))) :=
    (∏ j ∈ U, if b j then (1 : ℂ) else -torusFirstStepModeGauge y) *
      ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
  let rows := lastModeUltravioletRelativeRows Γ τ
    (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x coeff))
  finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows
    (lastMode_ultravioletRelativeRows_finite Γ τ κ ρ s b x coeff)

set_option backward.isDefEq.respectTransparency false in
/-- On the original grid, exchanging colour and negating the site implements
the signed dual on every balanced word. The two representative radii
combine to the common radius in the signed rows (§5.4.1 [`sec:infrared-scales`]). -/
private theorem lastMode_ultravioletSignedSameGrid_word
    {T : RGTorusShape} {n d k : ℕ} (y : Fin 3 → ℂ)
    (r : ℝ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (j : Fin k → Fin (2 * n))
    (hbal : (Finset.univ.filter (fun i => !(out (j i)).2 = true)).card =
      (Finset.univ.filter (fun i => !(out (j i)).2 = false)).card) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let b i := !(out (j i)).2
    let x i := torusFirstStepModeQuotientEquiv T (out (j i)).1
    let φ := lastModeSpatialGridMap y rB rW out grid p
    ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
      (ExteriorAlgebra.ιMulti ℂ k (fun i => (Pi.single (j i) 1 : GeneratorSpace n))) =
      ((∏ i, if b i then 1 else -torusFirstStepModeGauge y) * (r : ℂ)⁻¹ ^ k) •
        ∑ w : Fin k → Fin 2, ExteriorAlgebra.ιMulti ℂ k
          (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (if b i then jetBlackLabel (w i) else jetWhiteLabel (w i)) JetMultiIndex.zero (x i)) := by
  intro Γ τ rB rW b x φ
  let dual := firstBulkDualGeneratorMap d
  let g := torusFirstStepModeGauge y
  let v : ℂ := Fintype.card (HexCoord ⧸ Γ)
  let N : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  let B := -(f⁻¹ * (v * (g * (rW : ℂ)⁻¹)))
  let W := f * (N⁻¹ * (rB : ℂ)⁻¹)
  have hv : v = N := congrArg (fun n : ℕ => (n : ℂ))
    (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hv₀ : v ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hf : f ≠ 0 := by
    change (Real.sqrt (Fintype.card (HexCoord ⧸ Γ) : ℝ) : ℂ) ≠ 0
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  have hradius : (rB : ℂ) * (rW : ℂ) = (r : ℂ) * r := by
    have h : rB * rW = r * r := by
      dsimp only [rB, rW]
      field_simp [(Real.sqrt_pos_of_pos cut.cutoff.d.2).ne']
    exact_mod_cast h
  have hBW : B * W = (-g) * ((r : ℂ)⁻¹ * (r : ℂ)⁻¹) := by
    dsimp only [B, W]
    rw [← hv]
    calc
      _ = -g * ((v * v⁻¹) * (f * f⁻¹) * ((rB : ℂ)⁻¹ * (rW : ℂ)⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hv₀, mul_inv_cancel₀ hf, one_mul, one_mul,
        ← mul_inv, hradius, mul_inv]
  rw [ExteriorAlgebra.map_apply_ιMulti]
  simp only [Function.comp_def, LinearMap.comp_apply]
  let U i (w : Fin 2) := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
    (if b i then jetBlackLabel w else jetWhiteLabel w) JetMultiIndex.zero (x i)
  have hword (i : Fin k) :
      dual (φ (Pi.single (j i) 1)) = (if b i then B else W) • (∑ w, U i w) := by
    have hb (w : Fin 2) : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
    have hw (w : Fin 2) : (jetWhiteLabel w).val % 2 ≠ 0 := by simp [jetWhiteLabel]
    have hB (w : Fin 2) : infraredLabelFlavor (jetBlackLabel w) = w := by
      fin_cases w <;> decide
    have hW (w : Fin 2) : infraredLabelFlavor (jetWhiteLabel w) = w := by
      fin_cases w <;> decide
    dsimp only [φ]
    rw [lastModeSpatialGridMap_single]
    change dual ((if (out (j i)).2 then v * W else v⁻¹ * (f⁻¹ * (v * (g * (rW : ℂ)⁻¹)))) • ∑ w : Fin 2,
        finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
          (if (out (j i)).2 then jetBlackLabel w else jetWhiteLabel w)
            JetMultiIndex.zero (-x i)) = _
    simp only [map_smul, map_sum, Finset.smul_sum, U]
    apply Finset.sum_congr rfl
    intro w _
    cases ho : (out (j i)).2
    · have he : b i = true := by simp [b, ho]
      simp only [he, Bool.false_eq_true, ite_false, ite_true, finiteVolumeBBFSiteField,
        jetLegMultiplier_zero, one_mul, finiteVolumeBBFCharge, finiteVolumeBBFGridField,
        hw, hb, hB, hW, map_sum, map_smul, Finset.smul_sum, AddChar.inv_apply',
        AddChar.map_neg_eq_inv, inv_inv, smul_smul, dual, firstBulkDualGeneratorMap_white]
      apply Finset.sum_congr rfl
      intro χ _
      rw [smul_neg, ← neg_smul]
      change (-((v⁻¹ * (f⁻¹ * (v * (g * (rW : ℂ)⁻¹)))) * χ (x i))) • blackVector (grid.symm (w, χ)) =
        (B * (χ (x i) * v⁻¹)) • blackVector (grid.symm (w, χ))
      congr 1
      dsimp only [B]
      ring
    · have he : b i = false := by simp [b, ho]
      simp only [he, Bool.false_eq_true, ite_false, ite_true, finiteVolumeBBFSiteField,
        jetLegMultiplier_zero, one_mul, finiteVolumeBBFCharge, finiteVolumeBBFGridField,
        hw, hb, hB, hW, map_sum, map_smul, Finset.smul_sum, AddChar.inv_apply',
        AddChar.map_neg_eq_inv, smul_smul, dual, firstBulkDualGeneratorMap_black]
      apply Finset.sum_congr rfl
      intro χ _
      change ((v * W) * ((χ (x i))⁻¹ * v⁻¹)) • whiteVector (grid.symm (w, χ)) =
        (W * (χ (x i))⁻¹) • whiteVector (grid.symm (w, χ))
      congr 1
      calc
        _ = v * v⁻¹ * (W * (χ (x i))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hv₀, one_mul]
  change ExteriorAlgebra.ιMulti ℂ k (fun i => dual (φ (Pi.single (j i) 1))) = _
  simp_rw [hword]
  let wedge := (ExteriorAlgebra.ιMulti ℂ k (M := GeneratorSpace d)).toMultilinearMap
  change wedge (fun i => (if b i then B else W) • (∑ w, U i w)) = _
  rw [wedge.map_smul_univ, wedge.map_sum, ultraviolet_balancedScaleProducts b _ _ g _ hBW hbal]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The signed same-grid support sum is the dual of the positive-degree part
of the actual ultraviolet logarithm (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
private theorem LastModeMovingCoordinates.ultravioletSignedSameGrid_log
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (order : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let b j := !(out j).2
    let x j := torusFirstStepModeQuotientEquiv T (out j).1
    let W := S.ultravioletSiteLog β ξ hT cut r out order
    let φ := lastModeSpatialGridMap y rB rW out grid p
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
      (W - grassmannScalarPart d W • 1) =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * d)))).erase ∅,
        let j := U.orderEmbOfFin rfl
        coeff U • ∑ w : Fin U.card → Fin 2, ExteriorAlgebra.ιMulti ℂ U.card
          (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (if b (j i) then jetBlackLabel (w i) else jetWhiteLabel (w i))
            JetMultiIndex.zero (x (j i))) := by
  intro Γ τ rB rW b x W φ coeff
  let basis := monomialBasis d
  let term U := basis.coord U W • basis U
  have hsum := Finset.sum_erase_add (s := Finset.univ) term
    (Finset.mem_univ (∅ : Finset (Fin (2 * d))))
  rw [show ∑ U, term U = W from basis.sum_repr W] at hsum
  have h₀term : term ∅ = grassmannScalarPart d W • 1 := by
    dsimp only [term, basis]
    rw [monomialBasis_empty]
    rfl
  rw [h₀term, ← eq_sub_iff_add_eq] at hsum
  rw [← hsum, map_sum]
  apply Finset.sum_congr rfl
  intro U _
  let e := (U.orderEmbOfFin rfl).toEmbedding
  have hmap : Finset.univ.map e = U := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change j ∈ Set.range (U.orderEmbOfFin rfl) ↔ j ∈ U
    rw [Finset.range_orderEmbOfFin]
    rfl
  by_cases hU : basis.coord U W = 0
  · simp only [term, hU, zero_smul, map_zero]
    change 0 = (_ * (_ * basis.coord U W)) • _
    rw [hU, mul_zero, mul_zero, zero_smul]
  have hUbal := S.ultravioletLogCoefficient_colourBalanced β ξ hT cut r out order U hU
  have hfilter (v : Bool) :
      (Finset.univ.filter (fun i => b (e i) = v)).card = (U.filter (fun i => b i = v)).card := by
    have hf := Finset.filter_map (s := (Finset.univ : Finset (Fin U.card))) (f := e)
      (p := fun i => b i = v)
    rw [hmap] at hf
    simpa only [Finset.card_map, Function.comp_apply] using (congrArg Finset.card hf).symm
  have hbal :
      (Finset.univ.filter (fun i => b (e i) = true)).card =
        (Finset.univ.filter (fun i => b (e i) = false)).card := by
    rw [hfilter, hfilter]
    simpa only [b, Bool.not_eq_true_eq_eq_false, Bool.not_eq_false_eq_eq_true] using hUbal.symm
  have hword : basis U =
      ExteriorAlgebra.ιMulti ℂ U.card (fun i => (Pi.single (e i) 1 : GeneratorSpace d)) := by
    dsimp only [basis]
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card)]
    simp only [← Pi.basisFun_apply]
    rfl
  change ExteriorAlgebra.map _ (basis.coord U W • basis U) = _
  rw [map_smul, hword, lastMode_ultravioletSignedSameGrid_word y r cut out grid p e hbal,
    smul_smul]
  have hprod :
      (∏ i, if b (e i) then (1 : ℂ) else -torusFirstStepModeGauge y) =
      ∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y := by
    have hh := Finset.prod_map Finset.univ e (fun i => if b i then (1 : ℂ) else -torusFirstStepModeGauge y)
    rw [hmap] at hh
    exact hh.symm
  rw [hprod]
  change (_ * (_ * _)) • _ = coeff U • _
  unfold coeff
  apply congrArg (fun c : ℂ => c • _)
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Translation averaging preserves the signed same-grid exterior polynomial
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
private theorem LastModeMovingCoordinates.ultravioletSignedSameGrid_meanRows
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (order : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let b j := !(out j).2
    let x j := torusFirstStepModeQuotientEquiv T (out j).1
    let W := S.ultravioletSiteLog β ξ hT cut r out order
    let φ := lastModeSpatialGridMap y rB rW out grid p
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    let K := lastMode_ultravioletGroupedSiteRows b x coeff
    let ψ (a : JetLeg) (z : HexCoord ⧸ Γ) :=
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) a.1 a.2 z
    (∑ k ∈ Finset.range (2 * d), ∑ a : Fin (k + 2) → JetLeg,
      ∑ z : Fin (k + 2) → HexCoord ⧸ Γ, lastModeUltravioletMeanRows Γ K k a z •
        ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (a i) (z i))) =
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
        (W - grassmannScalarPart d W • 1) := by
  intro Γ τ rB rW b x W φ coeff K ψ
  let dual := firstBulkDualGeneratorMap m
  have hgroup (u : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)) :
      let b' j := !(u j).2
      let x' j := torusFirstStepModeQuotientEquiv T (u j).1
      let W' := S.ultravioletSiteLog β ξ hT cut r u order
      let coeff' (U : Finset (Fin (2 * d))) :=
        (∏ j ∈ U, if b' j then 1 else -torusFirstStepModeGauge y) *
          ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W')
      (∑ k ∈ Finset.range (2 * d), ∑ a : Fin (k + 2) → JetLeg,
        ∑ z : Fin (k + 2) → HexCoord ⧸ Γ,
          lastMode_ultravioletGroupedSiteRows b' x' coeff' k a z •
            ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (a i) (z i))) =
        ExteriorAlgebra.map (dual.comp (lastModeSpatialGridMap y rB rW u grid p))
          (W' - grassmannScalarPart d W' • 1) := by
    intro b' x' W' coeff'
    rw [lastMode_ultravioletGroupedSiteRows_sum Γ b' x' coeff' ψ,
      S.ultravioletSignedSameGrid_log β ξ hT cut r u grid p order]
    apply Finset.sum_subset
    · intro U hU
      simp only [Finset.mem_filter, true_and, Finset.mem_univ] at hU
      exact Finset.mem_erase.mpr ⟨by intro h; simp [h] at hU, Finset.mem_univ _⟩
    · intro U hU hU'
      have hne := (Finset.mem_erase.mp hU).1
      have hlo : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hhi : ¬ 2 ≤ U.card := fun h => hU' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hcard : U.card = 1 := by omega
      have hz : (monomialBasis d).coord U W' = 0 := by
        by_contra h
        have hb := S.ultravioletLogCoefficient_colourBalanced β ξ hT cut r u order U h
        have hs := Finset.card_filter_add_card_filter_not (s := U) (fun j => (u j).2 = true)
        simp only [Bool.eq_false_eq_not_eq_true] at hs
        omega
      simp only [coeff', hz, mul_zero, zero_smul]
  apply ultravioletMeanRows_sum
  intro t
  let e := torusFirstStepModeQuotientEquiv T
  let shift := e.symm (-t)
  let out' := out.trans (lastModeUltravioletVertexShift T shift)
  let iota := out'.trans out.symm
  have hout : out ∘ iota = out' := funext fun i => out.apply_symm_apply (out' i)
  have hlog : S.ultravioletSiteLog β ξ hT cut r out' order = W :=
    S.ultravioletSiteLog_shift hβ hξ hT cut r out shift order
  have hW : ExteriorAlgebra.map (torusFirstStepGeneratorPullback iota)
      (W - grassmannScalarPart d W • 1) = W - grassmannScalarPart d W • 1 := by
    rw [map_sub, map_smul, map_one]
    change ExteriorAlgebra.map (torusFirstStepGeneratorPullback iota)
      (S.ultravioletSiteLog β ξ hT cut r out order) - _ = _
    rw [← S.ultravioletSiteLog_comp β ξ hT cut r out iota order, hout, hlog]
  have hφ : (lastModeSpatialGridMap y rB rW out' grid p).comp
      (torusFirstStepGeneratorPullback iota) = φ := by
    rw [← hout]
    exact ultravioletSpatialGridMap_comp y rB rW out grid p iota
  have hx : (fun j => e (out' j).1) = fun j => x j + -t := by
    funext j
    change e ((out j).1 + shift) = e (out j).1 + -t
    rw [map_add, e.apply_symm_apply]
  have h := hgroup out'
  dsimp only at h
  rw [hlog, hx] at h
  simp_rw [show (fun j => !(out' j).2) = b from rfl] at h
  simp_rw [ultravioletGroupedSiteRows_add, sub_neg_eq_add] at h
  erw [h]
  conv => lhs; rw [← hW, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    LinearMap.comp_assoc, hφ]

set_option backward.isDefEq.respectTransparency false in
/-- At each order the signed same-grid chart is balanced and reads out to
the dual of the actual logarithm with its scalar removed (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
private theorem LastModeMovingCoordinates.ultravioletSignedSameGrid_chart
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (order : ℕ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let b j := !(out j).2
    let x j := torusFirstStepModeQuotientEquiv T (out j).1
    let W := S.ultravioletSiteLog β ξ hT cut r out order
    let φ := lastModeSpatialGridMap y rB rW out grid p
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    let K := lastMode_ultravioletGroupedSiteRows b x coeff
    let rows := lastModeUltravioletRelativeRows Γ τ (lastModeUltravioletMeanRows Γ K)
    ∃ hfin : finiteVolumeJetRowNorm Γ rows κ ρ s < ⊤,
      let U := finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows hfin
      WitnessGridChartBalanced U ∧
        finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s U =
          ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
            (W - grassmannScalarPart d W • 1) := by
  intro Γ τ rB rW b x W φ coeff K rows
  let A₀ := lastModeUltravioletMeanRows Γ K
  have hb (U : Finset (Fin (2 * d))) (hU : coeff U ≠ 0) :
      (U.filter (fun i => b i = true)).card = (U.filter (fun i => b i = false)).card := by
    have hn : (monomialBasis d).coord U W ≠ 0 := by
      intro h
      exact hU (by simp only [coeff, h, mul_zero])
    have hb := S.ultravioletLogCoefficient_colourBalanced β ξ hT cut r out order U hn
    simpa only [b, Bool.not_eq_true_eq_eq_false, Bool.not_eq_false_eq_eq_true] using hb.symm
  have hbalance (n : ℕ) (a : Fin (n + 2) → JetLeg)
      (hn : ¬ InfraredBalancedLabels (fun i => (a i).1)) (z : Fin (n + 2) → HexCoord ⧸ Γ) :
      A₀ n a z = 0 := by
    simp only [A₀, K, lastModeUltravioletMeanRows,
      ultravioletGroupedSiteRows_eq_zero_of_unbalanced b x coeff hb n a hn,
      Finset.sum_const_zero, mul_zero]
  have hzero (n : ℕ) (hn : 2 * d ≤ n) (a : Fin (n + 2) → JetLeg)
      (z : Fin (n + 2) → HexCoord ⧸ Γ) : A₀ n a z = 0 := by
    have hz (U : Finset (Fin (2 * d))) : U.card ≠ n + 2 := by
      have hU : U.card ≤ 2 * d := by simpa using U.card_le_univ
      omega
    simp only [A₀, K, lastModeUltravioletMeanRows, lastMode_ultravioletGroupedSiteRows,
      dite_eq_right (hz _), Finset.sum_const_zero, mul_zero]
  have hfin : finiteVolumeJetRowNorm Γ rows κ ρ s < ⊤ := by
    unfold finiteVolumeJetRowNorm
    rw [tsum_eq_sum (s := Finset.range (2 * d))]
    · apply ENNReal.sum_lt_top.mpr
      intro k _
      simp only [tsum_fintype]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by simp [Nat.factorial_pos])
          (ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)))
    · intro k hk
      have hr (a : Fin (k + 2) → JetLeg) (z : Fin (k + 1) → HexCoord ⧸ Γ) :
          rows k a z = 0 := by
        dsimp only [rows, lastModeUltravioletRelativeRows]
        rw [show lastModeUltravioletMeanRows Γ K k a (Fin.cons 0 z) = 0 from
          hzero k (Nat.le_of_not_lt (fun h => hk (Finset.mem_range.mpr h))) a _]
        simp
      simp [hr]
  refine ⟨hfin, ?_, ?_⟩
  · apply (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs _).mpr
    intro n a hn z
    rw [finiteVolumeJetChartDecode_encode]
    dsimp only [rows, lastModeUltravioletRelativeRows]
    rw [show lastModeUltravioletMeanRows Γ K n a (Fin.cons 0 z) = 0 from hbalance n a hn _]
    simp
  have hθ (z : ℤ × ℤ) : ‖(torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1 := by
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  rw [lastModeUltravioletRelativeRows_polynomial Γ p _ hθ grid A₀ hbalance
    (lastModeUltravioletMeanRows_add Γ K) κ ρ s hρ hs hfin,
    ← S.ultravioletSignedSameGrid_meanRows hβ hξ hT cut r out grid p order]
  have hm : m = 2 * d := by
    have ho := Nat.card_congr out
    have hg := Fintype.card_congr grid
    have he := Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv
    change Nat.card (Fin (2 * d)) =
      Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) at ho
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool] at ho
    simp only [FiniteVolumeBBFGrid, Fintype.card_fin, Fintype.card_prod, AddChar.card_eq] at hg
    change m = 2 * Fintype.card (HexCoord ⧸ Γ) at hg
    change Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) =
      Fintype.card (HexCoord ⧸ Γ) at he
    omega
  let ψ (a : JetLeg) (z : HexCoord ⧸ Γ) :=
    finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) a.1 a.2 z
  let term (k : ℕ) := ∑ a : Fin (k + 2) → JetLeg, ∑ z : Fin (k + 2) → HexCoord ⧸ Γ,
    A₀ k a z • ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (a i) (z i))
  calc
    _ = ∑ k ∈ Finset.range (2 * m), term k := by
      apply Finset.sum_congr rfl
      intro k _
      unfold term
      rw [← (Equiv.arrowProdEquivProdArrow (Fin (k + 2)) (fun _ => Fin 4)
        (fun _ => JetMultiIndex)).symm.sum_comp, Fintype.sum_prod_type]
      rfl
    _ = ∑ k ∈ Finset.range (2 * d), term k := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro k _ hk
        have hz := hzero k (Nat.le_of_not_lt (fun h => hk (Finset.mem_range.mpr h)))
        simp only [term, hz, zero_smul, Finset.sum_const_zero]
    _ = _ := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The summed chart used by the ultraviolet estimate reads out to the
signed dual of the physical ultraviolet logarithm, at the original grid
and character (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletSignedSameGrid_chart_tsum
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let b j := !(out j).2
    let x j := torusFirstStepModeQuotientEquiv T (out j).1
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) →
    let W := ∑' j, log j
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    let rows := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows b x coeff))
    let chart := finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows
      (lastMode_ultravioletRelativeRows_finite Γ τ κ ρ s b x coeff)
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p
    WitnessGridChartBalanced chart ∧
      finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s chart =
        ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
          (W - grassmannScalarPart d W • 1) := by
  intro Γ τ b x log hlog W coeff rows chart φ
  let c (v : Algebra d) (U : Finset (Fin (2 * d))) :=
    (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
      ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U v)
  let K (v : Algebra d) := lastMode_ultravioletGroupedSiteRows b x (c v)
  let R (v : Algebra d) := lastModeUltravioletRelativeRows Γ τ
    (lastModeUltravioletMeanRows Γ (K v))
  let C (v : Algebra d) := finiteVolumeJetChartEncode Γ κ ρ s hρ hs (R v)
    (lastMode_ultravioletRelativeRows_finite Γ τ κ ρ s b x (c v))
  have hadd (u v : Algebra d) (n : ℕ) (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → HexCoord ⧸ Γ) :
      K (u + v) n a z = K u n a z + K v n a z := by
    unfold K lastMode_ultravioletGroupedSiteRows
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro U _
    split_ifs with h
    · rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp [c, mul_add]
    · exact (zero_add 0).symm
  have hmul (t : ℂ) (v : Algebra d) (n : ℕ) (a : Fin (n + 2) → JetLeg)
      (z : Fin (n + 2) → HexCoord ⧸ Γ) : K (t • v) n a z = t * K v n a z := by
    unfold K lastMode_ultravioletGroupedSiteRows
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro U _
    split_ifs with h
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp [c, mul_left_comm]
    · exact (mul_zero t).symm
  let linear : Algebra d →ₗ[ℂ] FiniteVolumeJetChart Γ :=
    { toFun := C
      map_add' := by
        intro u v
        apply lp.ext
        funext i
        obtain ⟨n, a, z⟩ := i
        change _ * R (u + v) n a z = _ * R u n a z + _ * R v n a z
        simp only [R, lastModeUltravioletRelativeRows, lastModeUltravioletMeanRows, hadd,
          Finset.sum_add_distrib, mul_add, add_div]
      map_smul' := by
        intro t v
        apply lp.ext
        funext i
        obtain ⟨n, a, z⟩ := i
        change _ * R (t • v) n a z = t * (_ * R v n a z)
        simp only [R, lastModeUltravioletRelativeRows, lastModeUltravioletMeanRows, hmul,
          ← Finset.mul_sum, div_eq_mul_inv]
        ring }
  let L := linear.toContinuousLinearMap
  let term j := L (log j)
  have hsum := firstSourceExternal_norm_summable_of_coordinates log hlog
  have ht : Summable (fun j => ‖term j‖) :=
    (hsum.mul_left ‖L‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => L.le_opNorm (log j))
  have hchart : chart = ∑' j, term j := L.map_tsum hsum.of_norm
  let dual := ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
  let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
  have hterm (j : ℕ) : WitnessGridChartBalanced (term j) ∧
      read (term j) = dual (log j - grassmannScalarPart d (log j) • 1) := by
    obtain ⟨_, h⟩ := S.ultravioletSignedSameGrid_chart hβ hξ hT cut r out grid p
      j κ ρ s hρ hs
    exact h
  refine ⟨?_, ?_⟩
  · rw [hchart]
    intro n a ha z
    let ev := lp.evalCLM ℂ (fun _ : FiniteVolumeJetIndex Γ => ℂ) 1 ⟨n, a, z⟩
    change ev (∑' j, term j) = 0
    rw [ev.map_tsum ht.of_norm]
    simp only [show ∀ j, ev (term j) = 0 from fun j => (hterm j).1 n a ha z, tsum_zero]
  · change read chart = dual (W - grassmannScalarPart d W • 1)
    have hread : read (∑' j, term j) = ∑' j, read (term j) :=
      lastMode_ultravioletGridReadout_tsum Γ grid p τ κ ρ s term ht
    rw [hchart, hread]
    let positive : Algebra d →L[ℂ] Algebra m :=
      (dual.toLinearMap.comp
        (LinearMap.id - (grassmannScalarPart d).smulRight (1 : Algebra d))).toContinuousLinearMap
    change (∑' j, read (term j)) = positive W
    rw [show positive W = ∑' j, positive (log j) from positive.map_tsum hsum.of_norm]
    exact tsum_congr fun j => (hterm j).2

set_option backward.isDefEq.respectTransparency false in
/-- The compensated chart gives the signed dual of the literal
ultraviolet exponent on the outer active modes. Its diagonal
compensation is fixed by the dual (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletSignedSameGridSeed_of_chart_and_summable
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    (D : AdaptedInfraredCutoffData)
    (hcenter : ∀ ν, D.shell.p ν = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν)
    (hcutoff : ∀ q, adaptedInfraredCutoff D 0 q =
      physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member) q)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (κ ρ : ℝ) (hρ : 0 < ρ) :
    let p := D.shell.p
    let s := infraredScale D.shell 0
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) →
    let W := ∑' j, log j
    let chart := S.ultravioletSignedSameGridChart β ξ hT cut r out p κ ρ s hρ hs
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p
    ∀ hτ : ∀ v z, ‖τ v z‖ = 1,
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff D 0 (q i) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    let U := chart + lastMode_compensatingChart Γ τ κ ρ s (sourceFastSetup S.family S.member)
    let input := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs U
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let V := ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
        (W - grassmannScalarPart d W • 1) +
      bilinearForm m (Matrix.diagonal a)
    WitnessGridChartBalanced input ∧
      project (NormedSpace.exp V) = project (IsNilpotent.exp (read input)) ∧
      WitnessGridChartBalanced U ∧ project V = project (read U) := by
  intro p s hs Γ τ log hlog W chart φ
    hτ q active project read U input a V
  obtain ⟨hchart, hread⟩ := S.ultravioletSignedSameGrid_chart_tsum hβ hξ hT cut r
    out grid p κ ρ s hρ hs hlog
  let e : Fin (Fintype.card {i // i ∈ active}) ↪ Fin m :=
    (Fintype.equivFin {i // i ∈ active}).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have he (i : Fin (Fintype.card {i // i ∈ active})) : e i ∈ active :=
    ((Fintype.equivFin {i // i ∈ active}).symm i).property
  have hactive (i : Fin (Fintype.card {i // i ∈ active})) :
      0 < adaptedInfraredCutoff D 0 (q (e i)) := by
    have hn := (Finset.mem_filter.mp (he i)).2
    exact lt_of_le_of_ne (lastMode_adaptedCutoff_bounds D 0 (q (e i))).1 hn.symm
  obtain ⟨hcomp, hcompRead⟩ := S.compensatingForm_eq_activeOnsiteChart_of_chart D hcenter hcutoff grid e κ ρ s
    hρ hs hactive
  have hset : Finset.univ.image e = active := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
      exact he j
    · intro hi
      exact Finset.mem_image.mpr ⟨Fintype.equivFin _ ⟨i, hi⟩, Finset.mem_univ _, by simp [e]⟩
  have hp := lastModeGridRestriction_comp_inclusion e e.injective
  rw [hset] at hp
  let comp := lastMode_compensatingChart Γ τ κ ρ s (sourceFastSetup S.family S.member)
  have hc : project (bilinearForm m (Matrix.diagonal a)) = project (read comp) := by
    dsimp only [project]
    rw [← hp, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, AlgHom.comp_apply, hcompRead]
  have hU : WitnessGridChartBalanced U := hchart.add hcomp
  have hbal : WitnessGridChartBalanced input :=
    witnessGridChart_alternating_balanced Γ τ hτ κ ρ s hρ hs U hU
  have hθ (z : HexCoord) : ‖(torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1 := by
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hAlt : read input = read U :=
    witnessGridChartAlternating_polynomial_eq Γ p _ hθ grid κ ρ s hρ hs U
      ((witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs U).mp hU) hτ
  change read chart = ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ) (W - grassmannScalarPart d W • 1) at hread
  have hEq : project V = project (read input) := by
    dsimp only [V]
    rw [hAlt, show read U = read chart + read comp from
      finiteVolumeBBFGridChartPolynomial_add Γ p τ grid κ ρ s chart comp, hread, map_add, map_add, hc]
  have hnil := (witnessGridChartPolynomial_even_nilpotent Γ p τ grid κ ρ s hρ hs input hbal).2
  have hexp (F : Algebra m) : project (NormedSpace.exp F) = NormedSpace.exp (project F) :=
    NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) project
      project.toLinearMap.continuous_of_finiteDimensional F
      (by simpa only [NormedSpace.expSeries_radius_eq_top, Metric.mem_eball] using edist_lt_top F 0)
  refine ⟨hbal, ?_, hU, hEq.trans (congrArg project hAlt)⟩
  rw [← lastMode_exp_eq_nilpotent _ hnil, hexp, hexp, hEq]

set_option backward.isDefEq.respectTransparency false in
/-- The compensated chart gives the signed dual of the literal
ultraviolet exponent on the outer active modes. Its diagonal
compensation is fixed by the dual (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletSignedSameGridSeed_of_summable
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    {δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (hP : sourceFastSetup S.family S.member = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (κ ρ : ℝ) (hρ : 0 < ρ) :
    let p := M.infrared.shell.p
    let s := infraredScale M.infrared.shell 0
    let hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun j => ‖(monomialBasis d).coord U (log j)‖)) →
    let W := ∑' j, log j
    let chart := S.ultravioletSignedSameGridChart β ξ hT cut r out p κ ρ s hρ hs
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p
    ∀ hτ : ∀ v z, ‖τ v z‖ = 1,
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active := Finset.univ.filter (fun i => adaptedInfraredCutoff M.infrared 0 (q i) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let read := finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
    let U := chart + lastMode_compensatingChart Γ τ κ ρ s M.physical
    let input := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs U
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let V := ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
        (W - grassmannScalarPart d W • 1) +
      bilinearForm m (Matrix.diagonal a)
    WitnessGridChartBalanced input ∧
      project (NormedSpace.exp V) = project (IsNilpotent.exp (read input)) ∧
      WitnessGridChartBalanced U ∧ project V = project (read U) := by
  obtain ⟨hcenter, hcutoff⟩ := M.physicalOuterChart_eq (sourceFastSetup S.family S.member) hP hχ
  simpa only [hP] using S.ultravioletSignedSameGridSeed_of_chart_and_summable hβ hξ M.infrared hcenter hcutoff hT cut r out grid κ ρ hρ

end TiltedIsing.Impl.Transfer
