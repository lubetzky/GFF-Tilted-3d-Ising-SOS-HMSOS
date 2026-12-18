-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTranslatedLog
import Mathlib.Tactic

/-! # Translation averaging of the signed ultraviolet site rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Average the signed site coefficients over the choice of origin.
Absolute summation can still be bounded by the average of the masses
before cancellations. -/
@[expose] noncomputable def lastModeUltravioletMeanRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (K : LastModeUltravioletSiteRows Γ) :
    LastModeUltravioletSiteRows Γ :=
  fun n a z => (Fintype.card Q[Γ] : ℂ)⁻¹ * ∑ t : Q[Γ], K n a (fun i => z i + t)

theorem lastModeUltravioletMeanRows_add
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (K : LastModeUltravioletSiteRows Γ)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Q[Γ]) (t : Q[Γ]) :
    lastModeUltravioletMeanRows Γ K n a (fun i => z i + t) =
      lastModeUltravioletMeanRows Γ K n a z := by
  unfold lastModeUltravioletMeanRows
  simp only [add_assoc]
  congr 1
  exact Equiv.sum_comp (Equiv.addLeft t) (fun s => K n a (fun i => z i + s))

theorem lastModeUltravioletMeanRows_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (K : LastModeUltravioletSiteRows Γ)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Q[Γ]) :
    ‖lastModeUltravioletMeanRows Γ K n a z‖ ≤
      (Fintype.card Q[Γ] : ℝ)⁻¹ * ∑ t : Q[Γ], ‖K n a (fun i => z i + t)‖ := by
  rw [lastModeUltravioletMeanRows, norm_mul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

/-- The norm of the relative chart is bounded by the weighted mass of
the signed site expansion per quotient site. The chart factorial and
the unit-modulus relative-leg gauge cancel in this bound. -/
theorem lastModeUltravioletMeanRows_weightedNorm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (K : LastModeUltravioletSiteRows Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) :
    finiteVolumeJetRowNorm Γ
        (lastModeUltravioletRelativeRows Γ τ (lastModeUltravioletMeanRows Γ K)) κ ρ s ≤
      ∑' i : FiniteVolumeJetIndex Γ,
        ENNReal.ofReal ((ρ ^ (i.1 + 2) * s ^ ((i.1 + 2 : ℝ) / 2 - 2)) *
          (s ^ jetWordOrder i.2.1 *
            Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 i.2.2)))) *
          ((Fintype.card Q[Γ] : ℝ)⁻¹ *
            ∑ t : Q[Γ], ‖K i.1 i.2.1 (fun j => (Fin.cons 0 i.2.2 : Fin (i.1 + 2) → Q[Γ]) j + t)‖)) := by
  rw [lastModeUltravioletRelativeRows_weightedNorm Γ τ hτ _ κ ρ s hρ hs]
  apply ENNReal.tsum_le_tsum
  intro i
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left (lastModeUltravioletMeanRows_norm_le Γ K _ _ _)
    (by positivity)

private theorem ultravioletGroupedSiteRows_add
    {Γ : AddSubgroup (ℤ × ℤ)} {d : ℕ} (b : Fin (2 * d) → Bool)
    (x : Fin (2 * d) → Q[Γ]) (c : Finset (Fin (2 * d)) → ℂ) (t : Q[Γ])
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (z : Fin (n + 2) → Q[Γ]) :
    lastMode_ultravioletGroupedSiteRows b (fun j => x j + t) c n a z =
      lastMode_ultravioletGroupedSiteRows b x c n a (fun i => z i - t) := by
  unfold lastMode_ultravioletGroupedSiteRows
  apply Finset.sum_congr rfl
  intro U _
  split_ifs with h
  swap
  · rfl
  apply Finset.sum_congr rfl
  intro w _
  congr 2
  simp only [funext_iff, Function.comp_apply, eq_sub_iff_add_eq]

/-- Restricting the spatial chart also restricts the grid substitution.
This makes it possible to average the complete word expansions in
different translated coordinate orders. -/
private theorem ultravioletSpatialGridMap_comp
    {T : RGTorusShape} {d N m : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * N) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T)) (p : Fin 2 → ℝ × ℝ)
    (ι : Fin (2 * d) ≃ Fin (2 * N)) :
    (lastModeSpatialGridMap y rB rW (out ∘ ι) grid p).comp (torusFirstStepGeneratorPullback ι) =
      lastModeSpatialGridMap y rB rW out grid p := by
  apply (Pi.basisFun ℂ (Fin (2 * N))).ext
  intro j
  let i := ι.symm j
  have hj : ι i = j := ι.apply_symm_apply j
  simp only [Pi.basisFun_apply, LinearMap.comp_apply]
  rw [← hj, torusFirstStepGeneratorPullback_single ι ι.injective]
  rw [lastModeSpatialGridMap_single, lastModeSpatialGridMap_single]
  rfl

/-- Averaging complete exterior words leaves the polynomial unchanged
when each translated list represents the same polynomial. -/
private theorem ultravioletMeanRows_sum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m : ℕ} (b : ℕ)
    (K : LastModeUltravioletSiteRows Γ) (ψ : JetLeg → Q[Γ] → GeneratorSpace m)
    (X : Algebra m)
    (hX : ∀ t : Q[Γ], (∑ n ∈ Finset.range b, ∑ a : Fin (n + 2) → JetLeg,
      ∑ z : Fin (n + 2) → Q[Γ], K n a (fun i => z i + t) •
        ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => ψ (a i) (z i))) = X) :
    (∑ n ∈ Finset.range b, ∑ a : Fin (n + 2) → JetLeg, ∑ z : Fin (n + 2) → Q[Γ],
      lastModeUltravioletMeanRows Γ K n a z •
        ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => ψ (a i) (z i))) = X := by
  simp only [lastModeUltravioletMeanRows, mul_smul, Finset.sum_smul, ← Finset.smul_sum]
  simp_rw [Finset.sum_comm (t := (Finset.univ : Finset Q[Γ]))]
  simp only [hX, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_smul]

/-- The actual positive-degree ultraviolet logarithm is represented by
translation-invariant signed rows on the shifted grid. Averaging sums
complete exterior words, including the signs induced by the chart order
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.ultravioletGridLogCoefficient_eq_meanRows
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (r : ℕ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let volume : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let n : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let f := lastModeFourierNormalization T
    let rB := c / Real.sqrt cut.cutoff.d.1
    let rW := c * Real.sqrt cut.cutoff.d.1
    let W := S.ultravioletSiteLog β ξ hT cut c out r
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let b j := (out j).2
    let scale j := if b j then volume * (f * (n⁻¹ * (rB : ℂ)⁻¹))
      else volume⁻¹ * (f⁻¹ * (volume * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let K := lastMode_ultravioletGroupedSiteRows b x (fun U =>
      (monomialBasis d).coord U W * ∏ i, scale (U.orderEmbOfFin rfl i))
    let A := lastModeUltravioletMeanRows Γ K
    ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p)
        (W - grassmannScalarPart d W • 1) =
      ∑ k ∈ Finset.range (2 * d), ∑ a : Fin (k + 2) → JetLeg, ∑ z : Fin (k + 2) → Q[Γ],
        A k a z • ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i =>
          finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) (a i).1 (a i).2 (z i)) ∧
    (∀ k (a : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun i => (a i).1) →
      ∀ z, A k a z = 0) ∧
    ∀ (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s),
      let rows := lastModeUltravioletRelativeRows Γ τ A
      ∃ hfin : finiteVolumeJetRowNorm Γ rows κ ρ s < ⊤,
        finiteVolumeBBFGridChartPolynomial Γ p τ grid κ ρ s
          (finiteVolumeJetChartEncode Γ κ ρ s hρ hs rows hfin) =
        ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p)
          (W - grassmannScalarPart d W • 1) := by
  intro Γ τ volume n f rB rW W x b scale K A
  let ψ : JetLeg → Q[Γ] → GeneratorSpace m := fun a z =>
    finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) a.1 a.2 z
  let coeff U := (monomialBasis d).coord U W * ∏ i, scale (U.orderEmbOfFin rfl i)
  have hbalance (k : ℕ) (a : Fin (k + 2) → JetLeg)
      (h : ¬ InfraredBalancedLabels (fun i => (a i).1)) (z : Fin (k + 2) → Q[Γ]) :
      A k a z = 0 := by
    have hz := (S.ultravioletGridLogCoefficient_eq_groupedSiteRows β ξ hT cut c out grid p r).2
    change (Fintype.card Q[Γ] : ℂ)⁻¹ * ∑ t : Q[Γ], K k a (fun i => z i + t) = 0
    have hzero (t : Q[Γ]) : K k a (fun i => z i + t) = 0 := hz k a h _
    simp only [hzero, Finset.sum_const_zero, mul_zero]
  have hpoly : ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p)
        (W - grassmannScalarPart d W • 1) =
      ∑ k ∈ Finset.range (2 * d), ∑ a : Fin (k + 2) → JetLeg, ∑ z : Fin (k + 2) → Q[Γ],
        A k a z • ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (a i) (z i)) := by
    symm
    apply ultravioletMeanRows_sum
    intro t
    let e := torusFirstStepModeQuotientEquiv T
    let s := e.symm t
    let g := lastModeUltravioletVertexShift T s
    let out' := out.trans g
    let iota := out'.trans out.symm
    have hout : out ∘ iota = out' := by
      funext i
      exact out.apply_symm_apply (out' i)
    have hlog : S.ultravioletSiteLog β ξ hT cut c out' r = W :=
      S.ultravioletSiteLog_shift hβ hξ hT cut c out s r
    have hmap : ExteriorAlgebra.map (torusFirstStepGeneratorPullback iota) W = W := by
      change ExteriorAlgebra.map (torusFirstStepGeneratorPullback iota)
        (S.ultravioletSiteLog β ξ hT cut c out r) = _
      rw [← S.ultravioletSiteLog_comp β ξ hT cut c out iota r, hout]
      exact hlog
    have hgrid : ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out' grid p)
          (W - grassmannScalarPart d W • 1) =
        ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out grid p)
          (W - grassmannScalarPart d W • 1) := by
      have hm : (lastModeSpatialGridMap y rB rW out' grid p).comp
            (torusFirstStepGeneratorPullback iota) = lastModeSpatialGridMap y rB rW out grid p := by
        rw [← hout]
        exact ultravioletSpatialGridMap_comp y rB rW out grid p iota
      have hpositive : ExteriorAlgebra.map (torusFirstStepGeneratorPullback iota)
          (W - grassmannScalarPart d W • 1) = W - grassmannScalarPart d W • 1 := by
        rw [map_sub, map_smul, map_one, hmap]
      calc
        _ = ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out' grid p)
            (ExteriorAlgebra.map (torusFirstStepGeneratorPullback iota)
              (W - grassmannScalarPart d W • 1)) := by
          rw [hpositive]
        _ = _ := by
          rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hm]
    have hx : (fun j => -e (out' j).1) = fun j => x j + -t := by
      funext j
      change -e ((out j).1 + s) = -e (out j).1 + -t
      rw [map_add, neg_add, e.apply_symm_apply]
    have hsum := (S.ultravioletGridLogCoefficient_eq_groupedSiteRows β ξ hT cut c out' grid p r).1
    change ExteriorAlgebra.map (lastModeSpatialGridMap y rB rW out' grid p)
        (S.ultravioletSiteLog β ξ hT cut c out' r -
          grassmannScalarPart d (S.ultravioletSiteLog β ξ hT cut c out' r) • 1) =
      ∑ k ∈ Finset.range (2 * d), ∑ a : Fin (k + 2) → JetLeg,
        ∑ z : Fin (k + 2) → Q[Γ],
        lastMode_ultravioletGroupedSiteRows b (fun j => -e (out' j).1)
          (fun U => (monomialBasis d).coord U (S.ultravioletSiteLog β ξ hT cut c out' r) *
            ∏ i, scale (U.orderEmbOfFin rfl i)) k a z •
        ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (a i) (z i)) at hsum
    rw [hlog, hgrid, hx] at hsum
    simp_rw [ultravioletGroupedSiteRows_add, sub_neg_eq_add] at hsum
    exact hsum.symm
  refine ⟨hpoly, hbalance, ?_⟩
  intro κ ρ s hρ hs rows
  have hzero (k : ℕ) (hk : 2 * d ≤ k) (a : Fin (k + 2) → JetLeg)
      (z : Fin (k + 2) → Q[Γ]) : A k a z = 0 := by
    have hz (U : Finset (Fin (2 * d))) : U.card ≠ k + 2 := by
      have hU : U.card ≤ 2 * d := by simpa using U.card_le_univ
      omega
    simp only [A, K, lastModeUltravioletMeanRows, lastMode_ultravioletGroupedSiteRows,
      dite_eq_right (hz _), Finset.sum_const_zero, mul_zero]
  have hfin : finiteVolumeJetRowNorm Γ rows κ ρ s < ⊤ := by
    unfold finiteVolumeJetRowNorm
    rw [tsum_eq_sum (s := Finset.range (2 * d))]
    · apply ENNReal.sum_lt_top.mpr
      intro k _
      simp only [tsum_fintype]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top (by simp [Nat.factorial_pos]) (ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)))
    · intro k hk
      have hr (a : Fin (k + 2) → JetLeg) (z : Fin (k + 1) → Q[Γ]) : rows k a z = 0 := by
        simp [rows, lastModeUltravioletRelativeRows,
          hzero k (Nat.le_of_not_lt (fun h => hk (Finset.mem_range.mpr h))) a]
      simp [hr]
  refine ⟨hfin, ?_⟩
  have hθ (z : ℤ × ℤ) : ‖(torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1 := by
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  rw [lastModeUltravioletRelativeRows_polynomial Γ p _ hθ grid A hbalance
    (lastModeUltravioletMeanRows_add Γ K) κ ρ s hρ hs hfin, hpoly]
  have hm : m = 2 * d := by
    have ho := Nat.card_congr out
    have hg := Fintype.card_congr grid
    have he := Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv
    change Nat.card (Fin (2 * d)) =
      Nat.card ((HexCoord ⧸ rgPeriodLattice T.basis) × Bool) at ho
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_bool] at ho
    simp only [FiniteVolumeBBFGrid, Fintype.card_fin, Fintype.card_prod, AddChar.card_eq] at hg
    change m = 2 * Fintype.card Q[Γ] at hg
    change Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = Fintype.card Q[Γ] at he
    omega
  symm
  calc
    _ = ∑ k ∈ Finset.range (2 * d), ∑ α : Fin (k + 2) → Fin 4,
        ∑ l : Fin (k + 2) → JetMultiIndex, ∑ z : Fin (k + 2) → Q[Γ],
          A k (fun i => (α i, l i)) z •
            ExteriorAlgebra.ιMulti ℂ (k + 2) (fun i => ψ (α i, l i) (z i)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [← (Equiv.arrowProdEquivProdArrow (Fin (k + 2)) (fun _ => Fin 4)
          (fun _ => JetMultiIndex)).symm.sum_comp, Fintype.sum_prod_type]
      rfl
    _ = _ := by
      apply Finset.sum_subset
      · exact Finset.range_mono (by omega)
      · intro k _ hk
        have hz := hzero k (Nat.le_of_not_lt (fun h => hk (Finset.mem_range.mpr h)))
        simp only [hz, zero_smul, Finset.sum_const_zero]

end TiltedIsing.Impl.Transfer
