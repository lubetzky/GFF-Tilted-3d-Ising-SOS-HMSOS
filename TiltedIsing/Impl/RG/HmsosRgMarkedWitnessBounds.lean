-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgUnrestrictedActivity
public import TiltedIsing.Impl.RG.RGMarkedOverlapUnrestrictedBudget
public import TiltedIsing.Impl.RG.HmsosRgCovariance
public import TiltedIsing.Impl.RG.HmsosRgAdmissible
public import TiltedIsing.Impl.RG.MarkedActivityNumerics
public import TiltedIsing.Impl.Lozenge.TorusCardinality

import Mathlib.Tactic

/-! # Marked witness bounds for the canonical HMSOS family

The marked patterns are the nonzero fat-envelope supports on the complete
connected quotient partial-matching carrier. The overlap estimate sums over
all inner patterns in `RGTorusPattern`, using the unrestricted activity and
collection bounds proved in the preceding modules.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos Filter Topology
noncomputable section
open scoped Classical

local instance instDecidableEqHmsosMarkedPattern (T : RGTorusShape) :
    DecidableEq (RGTorusPattern T) := Classical.decEq _
local instance instDecidableEqHmsosMarkedPatternFamily (T : RGTorusShape) :
    DecidableEq (Finset (RGTorusPattern T)) := Classical.decEq _
local instance instDecidableEqHmsosMarkedVertex (T : RGTorusShape) :
    DecidableEq (QuotientHexVertex (rgPeriodLattice T.basis)) := inferInstance

private theorem hmsosRgMarked_quotientVertexCard
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂) :
    Nat.card (QuotientHexVertex (rgPeriodLattice T.basis)) =
      2 * torusArea n Θ₁ Θ₂ := by
  letI : Finite (DiagonalTorus n Θ₁ Θ₂) := diagonalTorusFinite n Θ₁ Θ₂
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  rw [Nat.card_congr (rgQuotientVertexEquiv hL)]
  change Nat.card (DiagonalTorus n Θ₁ Θ₂ × Bool) = _
  rw [Nat.card_prod, diagonalTorus_card]
  simp
  <;> ring

/-- A quotient pattern occupies at most six times the period-cell area.
The bound follows from the exact edge-orbit carrier and the determinant
cardinality of the diagonal torus. -/
private theorem hmsosRgMarked_patternSize_le_area
    (T : RGTorusShape) (n Θ₁ Θ₂ : ℕ+)
    (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (P : RGTorusPattern T) :
    rgTorusPatternSize P ≤ 6 * torusArea n Θ₁ Θ₂ := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  letI : Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := Fintype.ofFinite _
  letI : Fintype (RGTorusBlackVertex T) := inferInstance
  letI : Fintype (RGTorusEdgeOrbit T) := inferInstance
  have hblack : Nat.card (RGTorusBlackVertex T) ≤
      Nat.card (QuotientHexVertex (rgPeriodLattice T.basis)) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have hedge : Nat.card (RGTorusEdgeOrbit T) =
      Nat.card (RGTorusBlackVertex T) * 3 := by
    change Nat.card (RGTorusBlackVertex T × Fin 3) = _
    simp [Nat.card_prod]
  have hP : P.1.card ≤ Nat.card (RGTorusEdgeOrbit T) := by
    have h := Finset.card_le_univ P.1
    simpa only [Nat.card_eq_fintype_card] using h
  calc
    rgTorusPatternSize P = P.1.card := rfl
    _ ≤ Nat.card (RGTorusEdgeOrbit T) := hP
    _ = Nat.card (RGTorusBlackVertex T) * 3 := hedge
    _ ≤ Nat.card (QuotientHexVertex (rgPeriodLattice T.basis)) * 3 :=
      Nat.mul_le_mul_right 3 hblack
    _ = 6 * torusArea n Θ₁ Θ₂ := by
      have hvertex := hmsosRgMarked_quotientVertexCard T n Θ₁ Θ₂ hL
      rw [hvertex]
      omega

private theorem hmsosRgMarked_area_le_shape
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : RGTorusPattern T,
      (rgTorusPatternSize P : ℝ) ≤ M * (T.scale : ℝ) ^ 2 := by
  obtain ⟨_, C, hc, _, hC, hslopes⟩ := compactPositiveSlopes_bounds K hK
  let p := hmsosRgShapePeriods T hT
  have hp := (hmsosRgShapePeriods_spec T hT).1
  have hslope := hslopes _ hp.2
  have hn : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.pos
  have hθ₁ : ((p.2.1 : ℕ) : ℝ) ≤ C * (p.1 : ℕ) :=
    (div_le_iff₀ hn).mp hslope.2.1
  have hθ₂ : ((p.2.2 : ℕ) : ℝ) ≤ C * (p.1 : ℕ) :=
    (div_le_iff₀ hn).mp hslope.2.2
  have harea : (torusArea p.1 p.2.1 p.2.2 : ℝ) ≤
      (1 + 2 * C) * (p.1 : ℝ) ^ 2 := by
    unfold torusArea
    push_cast
    calc
      (p.1 : ℝ) * ((p.1 : ℝ) + (p.2.1 : ℝ) + (p.2.2 : ℝ)) ≤
          (p.1 : ℝ) * ((p.1 : ℝ) + C * (p.1 : ℝ) + C * (p.1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hn.le
      _ = (1 + 2 * C) * (p.1 : ℝ) ^ 2 := by ring
  have hscale : T.scale = p.1 := hmsosRgShapePeriods_scale T hT
  refine ⟨6 * (1 + 2 * C), by positivity, ?_⟩
  intro P
  rw [hscale]
  have hcard := hmsosRgMarked_patternSize_le_area T p.1 p.2.1 p.2.2
    (hmsosRgShapePeriods_lattice T hT) P
  have hcardR : (rgTorusPatternSize P : ℝ) ≤
      6 * (torusArea p.1 p.2.1 p.2.2 : ℝ) := by exact_mod_cast hcard
  calc
    (rgTorusPatternSize P : ℝ) ≤
        6 * (torusArea p.1 p.2.1 p.2.2 : ℝ) := hcardR
    _ ≤ 6 * ((1 + 2 * C) * (p.1 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left harea (by norm_num)
    _ = 6 * (1 + 2 * C) * (p.1 : ℝ) ^ 2 := by ring

/-- Uniform finite-torus size bound used in the marked activity rate. -/
theorem hmsosRgMarked_uniform_patternSize_bound
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ M : ℝ, 0 < M ∧ ∀ T ∈ hmsosRgTori K, ∀ P : RGTorusPattern T,
      (rgTorusPatternSize P : ℝ) ≤ M * (T.scale : ℝ) ^ 2 := by
  obtain ⟨_, C, _, _, hC, hslopes⟩ := compactPositiveSlopes_bounds K hK
  let M := 6 * (1 + 2 * C)
  refine ⟨M, by dsimp [M]; positivity, ?_⟩
  intro T hT P
  let p := hmsosRgShapePeriods T hT
  have hp := (hmsosRgShapePeriods_spec T hT).1
  have hslope := hslopes _ hp.2
  have hn : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.pos
  have hθ₁ : ((p.2.1 : ℕ) : ℝ) ≤ C * (p.1 : ℕ) :=
    (div_le_iff₀ hn).mp hslope.2.1
  have hθ₂ : ((p.2.2 : ℕ) : ℝ) ≤ C * (p.1 : ℕ) :=
    (div_le_iff₀ hn).mp hslope.2.2
  have harea : (torusArea p.1 p.2.1 p.2.2 : ℝ) ≤
      (1 + 2 * C) * (p.1 : ℝ) ^ 2 := by
    unfold torusArea
    push_cast
    calc
      (p.1 : ℝ) * ((p.1 : ℝ) + (p.2.1 : ℝ) + (p.2.2 : ℝ)) ≤
          (p.1 : ℝ) * ((p.1 : ℝ) + C * (p.1 : ℝ) + C * (p.1 : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hn.le
      _ = (1 + 2 * C) * (p.1 : ℝ) ^ 2 := by ring
  have hscale : T.scale = p.1 := hmsosRgShapePeriods_scale T hT
  rw [hscale]
  have hcard := hmsosRgMarked_patternSize_le_area T p.1 p.2.1 p.2.2
    (hmsosRgShapePeriods_lattice T hT) P
  have hcardR : (rgTorusPatternSize P : ℝ) ≤
      6 * (torusArea p.1 p.2.1 p.2.2 : ℝ) := by exact_mod_cast hcard
  dsimp [M]
  calc
    (rgTorusPatternSize P : ℝ) ≤
        6 * (torusArea p.1 p.2.1 p.2.2 : ℝ) := hcardR
    _ ≤ 6 * ((1 + 2 * C) * (p.1 : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left harea (by norm_num)
    _ = 6 * (1 + 2 * C) * (p.1 : ℝ) ^ 2 := by ring

/-- Compact-slope constant bounding every quotient pattern by the square of the period scale. -/
noncomputable def hmsosRgMarkedSizeConstant
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) : ℝ :=
  Classical.choose (hmsosRgMarked_uniform_patternSize_bound K hK)

private theorem hmsosRgMarkedSizeConstant_pos
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    0 < hmsosRgMarkedSizeConstant K hK :=
  (Classical.choose_spec (hmsosRgMarked_uniform_patternSize_bound K hK)).1

private theorem hmsosRgMarkedSizeConstant_spec
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K) (P : RGTorusPattern T) :
    (rgTorusPatternSize P : ℝ) ≤
      hmsosRgMarkedSizeConstant K hK * (T.scale : ℝ) ^ 2 :=
  (Classical.choose_spec (hmsosRgMarked_uniform_patternSize_bound K hK)).2 T hT P

/-- Exponential entropy rate for rooted marked patterns (Definition 4.4 [`def:rg-witness`]). -/
noncomputable def hmsosRgMarkedRate
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  let D := hmsosRgAdmissible K hK
  D.epsilon β + D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK) /
    Real.sqrt (historyBudget β)

/-- Unrestricted thin/fat rooted-activity majorant (Definition 4.4 [`def:rg-witness`]). -/
noncomputable def hmsosRgMarkedActivityMajorant
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  let D := hmsosRgAdmissible K hK
  4 * Real.exp (-((D.c₀ * Real.rpow β (2 / 5)) / 3)) +
    4 * Real.sqrt (historyBudget β) *
      Real.exp (-Real.sqrt (historyBudget β) / 2)

/-- Total collection error in the unrestricted marked-overlap estimate
(Definition 4.4 [`def:rg-witness`]). -/
noncomputable def hmsosRgMarkedCollectionError
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  markedCollectionError (hmsosRgMarkedRate K hK) (hmsosRgMarkedActivityMajorant K hK) β +
    Real.log (historyBudget β) / historyBudget β

private theorem hmsosRgMarkedRate_tendsto
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Tendsto (hmsosRgMarkedRate K hK) atTop (𝓝 0) := by
  let D := hmsosRgAdmissible K hK
  have hB : Tendsto historyBudget atTop atTop :=
    (hmsosRgVerifiedCore K hK).fatSize_tendsto_top
  have hsqrt := Real.tendsto_sqrt_atTop.comp hB
  have hinv := tendsto_inv_atTop_zero.comp hsqrt
  change Tendsto (fun β => D.epsilon β +
    D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK) /
      Real.sqrt (historyBudget β)) atTop (𝓝 0)
  have hε : Tendsto D.epsilon atTop (𝓝 0) := by
    change Tendsto (hmsosRgVerifiedCore K hK).epsilon atTop (𝓝 0)
    exact (hmsosRgVerifiedCore K hK).epsilon_tendsto_zero
  have htail : Tendsto (fun β => D.shapeConstant * Real.sqrt
      (hmsosRgMarkedSizeConstant K hK) /
      Real.sqrt (historyBudget β)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      hinv.const_mul (D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK))
  simpa only [add_zero] using hε.add htail

private theorem hmsosRgMarkedActivityMajorant_tendsto
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Tendsto (hmsosRgMarkedActivityMajorant K hK) atTop (𝓝 0) := by
  let D := hmsosRgAdmissible K hK
  change Tendsto (fun β : ℝ => 4 * Real.exp (-(D.c₀ * β ^ (2 / 5 : ℝ) / 3)) +
    4 * Real.sqrt (historyBudget β) *
      Real.exp (-Real.sqrt (historyBudget β) / 2)) atTop (𝓝 0)
  convert markedActivityMajorant_tendsto 4 D.c₀ D.c₀_pos using 1 <;>
    ext β <;> congr 2 <;> ring

private theorem hmsosRgMarkedCollectionError_tendsto
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Tendsto (hmsosRgMarkedCollectionError K hK) atTop (𝓝 0) := by
  have hB : Tendsto historyBudget atTop atTop :=
    (hmsosRgVerifiedCore K hK).fatSize_tendsto_top
  have hlog : Tendsto (fun β => Real.log (historyBudget β) / historyBudget β)
      atTop (𝓝 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hB
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using hh
  change Tendsto (fun β => markedCollectionError (hmsosRgMarkedRate K hK)
      (hmsosRgMarkedActivityMajorant K hK) β +
      Real.log (historyBudget β) / historyBudget β) atTop (𝓝 0)
  simpa using (markedCollectionError_tendsto_of_rates
    (hmsosRgMarkedRate_tendsto K hK)
    (hmsosRgMarkedActivityMajorant_tendsto K hK)).add hlog

/-- Damping scale used by the marked collection bound (Definition 4.4 [`def:rg-witness`]). -/
def hmsosRgMarkedDamping
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  markedDamping (hmsosRgMarkedRate K hK) β

/-- Eventual hypotheses for the marked rooted activity and collection estimates. -/
def hmsosRgMarkedGood (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β : ℝ) : Prop :=
  (hmsosRgVerifiedCore K hK).betaThreshold ≤ β ∧
    Real.exp 1 ≤ historyBudget β ∧ 0 < hmsosRgMarkedDamping K hK β ∧
    hmsosRgMarkedDamping K hK β ≤ 1 ∧
    (hmsosRgAdmissible K hK).C₀ * Real.exp
        (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 2) ≤ 1 / 2 ∧
    (hmsosRgAdmissible K hK).C₀ * Real.exp
        (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 2) ≤
      Real.exp (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 3) ∧
    (hmsosRgMarkedDamping K hK β)⁻¹ *
        Real.exp (-hmsosRgMarkedDamping K hK β * historyBudget β / 2) ≤
      Real.sqrt (historyBudget β) *
        Real.exp (-Real.sqrt (historyBudget β) / 2) ∧
    (hmsosRgMarkedDamping K hK β)⁻¹ ≤ Real.sqrt (historyBudget β) ∧
    (hmsosRgMarkedRate K hK β) ≥ 0 ∧
    (hmsosRgMarkedActivityMajorant K hK β) ≥ 0 ∧
    (hmsosRgMarkedCollectionError K hK β) ≥ 0

theorem hmsosRgMarkedGood_eventually
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, hmsosRgMarkedGood K hK β := by
  let D := hmsosRgAdmissible K hK
  have hB : Tendsto historyBudget atTop atTop :=
    (hmsosRgVerifiedCore K hK).fatSize_tendsto_top
  have hζ : Tendsto (hmsosRgMarkedDamping K hK) atTop (𝓝 0) :=
    markedDamping_tendsto_of_rate (hmsosRgMarkedRate_tendsto K hK)
  have hthin := markedThinRatios_eventually D.C₀ D.c₀ D.c₀_pos
  have hBexp : ∀ᶠ β : ℝ in atTop, Real.exp 1 ≤ historyBudget β :=
    hB.eventually (eventually_ge_atTop (Real.exp 1))
  have hζsmall : ∀ᶠ β : ℝ in atTop, hmsosRgMarkedDamping K hK β ≤ 1 :=
    hζ.eventually (eventually_le_nhds (by norm_num))
  have hζpos : ∀ᶠ β : ℝ in atTop, 0 < hmsosRgMarkedDamping K hK β := by
    filter_upwards [eventually_ge_atTop (hmsosRgVerifiedCore K hK).betaThreshold,
      hB.eventually (eventually_gt_atTop 0)] with β hβ hBβ
    have hs : 0 < Real.sqrt (historyBudget β) := Real.sqrt_pos.mpr hBβ
    unfold hmsosRgMarkedDamping markedDamping hmsosRgMarkedRate
    have he : 0 < (hmsosRgVerifiedCore K hK).epsilon β :=
      (hmsosRgVerifiedCore K hK).epsilon_pos β hβ
    have hc : 0 < D.shapeConstant *
        Real.sqrt (hmsosRgMarkedSizeConstant K hK) :=
      mul_pos D.shapeConstant_pos
        (Real.sqrt_pos.mpr (hmsosRgMarkedSizeConstant_pos K hK))
    have ht : 0 < (D.shapeConstant *
        Real.sqrt (hmsosRgMarkedSizeConstant K hK)) /
        Real.sqrt (historyBudget β) :=
      div_pos hc hs
    have hr : 0 < D.epsilon β +
        (D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK)) /
          Real.sqrt (historyBudget β) := add_pos he ht
    change 0 < 4 * (D.epsilon β +
      (D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK)) /
        Real.sqrt (historyBudget β)) + (Real.sqrt (historyBudget β))⁻¹
    exact add_pos (mul_pos (by norm_num) hr) (inv_pos.mpr hs)
  have hinv : ∀ᶠ β : ℝ in atTop,
      (hmsosRgMarkedDamping K hK β)⁻¹ ≤ Real.sqrt (historyBudget β) := by
    filter_upwards [eventually_ge_atTop (hmsosRgVerifiedCore K hK).betaThreshold,
      hB.eventually (eventually_gt_atTop 0), hζpos] with β hβ hBβ hζβ
    have hs : 0 < Real.sqrt (historyBudget β) := Real.sqrt_pos.mpr hBβ
    have hζroot : (Real.sqrt (historyBudget β))⁻¹ ≤
        hmsosRgMarkedDamping K hK β := by
      unfold hmsosRgMarkedDamping markedDamping
      have hρ : 0 ≤ hmsosRgMarkedRate K hK β := by
        unfold hmsosRgMarkedRate
        have hD : 0 < D.epsilon β := by
          exact (hmsosRgVerifiedCore K hK).epsilon_pos β hβ
        have hc : 0 ≤ D.shapeConstant *
            Real.sqrt (hmsosRgMarkedSizeConstant K hK) :=
          (mul_nonneg D.shapeConstant_pos.le
            (Real.sqrt_nonneg _))
        have ht : 0 ≤ (D.shapeConstant *
            Real.sqrt (hmsosRgMarkedSizeConstant K hK)) /
            Real.sqrt (historyBudget β) :=
          div_nonneg hc (Real.sqrt_nonneg _)
        change 0 ≤ D.epsilon β +
          (D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK)) /
            Real.sqrt (historyBudget β)
        exact add_nonneg hD.le ht
      exact le_add_of_nonneg_left (mul_nonneg (by norm_num) hρ)
    rw [inv_eq_one_div, div_le_iff₀ hζβ]
    have hh := mul_le_mul_of_nonneg_left hζroot hs.le
    simpa only [one_mul, mul_inv_cancel₀ hs.ne'] using hh
  have htail : ∀ᶠ β : ℝ in atTop,
      (hmsosRgMarkedDamping K hK β)⁻¹ *
        Real.exp (-hmsosRgMarkedDamping K hK β * historyBudget β / 2) ≤
      Real.sqrt (historyBudget β) *
        Real.exp (-Real.sqrt (historyBudget β) / 2) := by
    filter_upwards [eventually_ge_atTop (hmsosRgVerifiedCore K hK).betaThreshold,
      hB.eventually (eventually_gt_atTop 0), hinv] with β hβ hBβ hinv
    have hε : 0 ≤ hmsosRgMarkedRate K hK β := by
      unfold hmsosRgMarkedRate
      have he : 0 < (hmsosRgVerifiedCore K hK).epsilon β :=
        (hmsosRgVerifiedCore K hK).epsilon_pos β hβ
      have hc : 0 ≤ D.shapeConstant *
          Real.sqrt (hmsosRgMarkedSizeConstant K hK) :=
        (mul_nonneg D.shapeConstant_pos.le (Real.sqrt_nonneg _))
      have ht : 0 ≤ (D.shapeConstant *
          Real.sqrt (hmsosRgMarkedSizeConstant K hK)) /
          Real.sqrt (historyBudget β) :=
        div_nonneg hc (Real.sqrt_nonneg _)
      change 0 ≤ D.epsilon β +
        (D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK)) /
          Real.sqrt (historyBudget β)
      exact add_nonneg he.le ht
    exact markedDamping_tail_bound_of_nonneg (historyBudget β)
      (hmsosRgMarkedRate K hK β) hBβ hε
  have hρnonneg : ∀ᶠ β : ℝ in atTop, 0 ≤ hmsosRgMarkedRate K hK β := by
    filter_upwards [eventually_ge_atTop (hmsosRgVerifiedCore K hK).betaThreshold] with β hβ
    unfold hmsosRgMarkedRate
    have he : 0 < (hmsosRgVerifiedCore K hK).epsilon β :=
      (hmsosRgVerifiedCore K hK).epsilon_pos β hβ
    have hc : 0 ≤ D.shapeConstant *
        Real.sqrt (hmsosRgMarkedSizeConstant K hK) :=
      mul_nonneg D.shapeConstant_pos.le (Real.sqrt_nonneg _)
    have ht : 0 ≤ (D.shapeConstant *
        Real.sqrt (hmsosRgMarkedSizeConstant K hK)) /
        Real.sqrt (historyBudget β) :=
      div_nonneg hc (Real.sqrt_nonneg _)
    change 0 ≤ D.epsilon β +
      (D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK)) /
        Real.sqrt (historyBudget β)
    exact add_nonneg he.le ht
  have haNonneg : ∀ᶠ β : ℝ in atTop, 0 ≤ hmsosRgMarkedActivityMajorant K hK β := by
    filter_upwards [] with β
    unfold hmsosRgMarkedActivityMajorant
    positivity
  have herrNonneg : ∀ᶠ β : ℝ in atTop,
      0 ≤ hmsosRgMarkedCollectionError K hK β := by
    filter_upwards [hBexp, hζpos, hρnonneg, haNonneg,
      hB.eventually (eventually_gt_atTop 0)] with β hB hζ hρ ha hBpos
    unfold hmsosRgMarkedCollectionError markedCollectionError
    have hlog : 0 ≤ Real.log (historyBudget β) :=
      Real.log_nonneg ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hB)
    have hBpos' : 0 < historyBudget β := (Real.exp_pos 1).trans_le hB
    have hinvroot : 0 ≤ (Real.sqrt (historyBudget β))⁻¹ :=
      inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hζ' : 0 ≤ markedDamping (hmsosRgMarkedRate K hK) β := by
      simpa [hmsosRgMarkedDamping] using hζ.le
    have hterm : 0 ≤ Real.log (historyBudget β) / historyBudget β :=
      div_nonneg hlog hBpos'.le
    change 0 ≤ markedDamping (hmsosRgMarkedRate K hK) β +
      2 * hmsosRgMarkedActivityMajorant K hK β +
      hmsosRgMarkedRate K hK β +
      Real.log (historyBudget β) / historyBudget β +
      Real.log (historyBudget β) / historyBudget β
    positivity
  filter_upwards [eventually_ge_atTop (hmsosRgVerifiedCore K hK).betaThreshold,
    hBexp,hζpos,hζsmall,hthin,htail,hinv,hρnonneg,haNonneg,herrNonneg]
      with β hβ hB hζpos hζsmall hthin htail hinv hρ ha he
  exact ⟨hβ,hB,hζpos,hζsmall,hthin.1,hthin.2,htail,hinv,hρ,ha,he⟩

/-- A large-temperature cutoff at which the HMSOS marked-envelope budget holds
(Definition 4.4 [`def:rg-witness`]). -/
noncomputable def hmsosRgMarkedThreshold
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) : ℝ :=
  Classical.choose (eventually_atTop.mp (hmsosRgMarkedGood_eventually K hK))

/-- Every temperature above the selected cutoff satisfies the marked budget hypotheses. -/
theorem hmsosRgMarkedThreshold_spec
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : hmsosRgMarkedThreshold K hK ≤ β) : hmsosRgMarkedGood K hK β :=
  Classical.choose_spec (eventually_atTop.mp (hmsosRgMarkedGood_eventually K hK)) β hβ

/-- Marked activity error selected from the eventual overlap budget
(Definition 4.4 [`def:rg-witness`]). -/
noncomputable def hmsosRgMarkedEpsilon
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  if hmsosRgMarkedThreshold K hK ≤ β then
    |hmsosRgMarkedCollectionError K hK β| +
      Real.log (historyBudget β) / historyBudget β +
      (Real.sqrt (historyBudget β))⁻¹
  else 1

/-- The selected marked error is positive throughout the admissible temperature range. -/
theorem hmsosRgMarkedEpsilon_pos
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    0 < hmsosRgMarkedEpsilon K hK β := by
  by_cases hcut : hmsosRgMarkedThreshold K hK ≤ β
  · rcases hmsosRgMarkedThreshold_spec K hK β hcut with
      ⟨_, hB, _, _, _, _, _, _, _, _, herr⟩
    rw [hmsosRgMarkedEpsilon, if_pos hcut]
    have hBpos : 0 < historyBudget β := by
      have hβpos := (hmsosRgAdmissible K hK).beta_positive β hβ
      unfold historyBudget
      positivity
    have hBge : 1 ≤ historyBudget β := by
      calc
        (1 : ℝ) ≤ 2 := by norm_num
        _ ≤ Real.exp 1 := Real.exp_one_gt_two.le
        _ ≤ historyBudget β := hB
    have hlog : 0 ≤ Real.log (historyBudget β) / historyBudget β :=
      div_nonneg (Real.log_nonneg hBge) hBpos.le
    have hinv : 0 < (Real.sqrt (historyBudget β))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr hBpos)
    have herr' : 0 ≤ |hmsosRgMarkedCollectionError K hK β| := abs_nonneg _
    positivity
  · simp [hmsosRgMarkedEpsilon, hcut]

/-- Fat-support radius for the marked witness family, equal to half the source fat radius
above the cutoff (Definition 4.3 [`def:rg-admissible`]). -/
noncomputable def hmsosRgMarkedRadius
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ) : ℝ :=
  if hmsosRgMarkedThreshold K hK ≤ β then historyRadius β / 2 else 1

/-- The marked error envelope vanishes at high inverse temperature. -/
theorem hmsosRgMarkedEpsilon_tendsto
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Tendsto (hmsosRgMarkedEpsilon K hK) atTop (𝓝 0) := by
  have hB : Tendsto historyBudget atTop atTop :=
    (hmsosRgVerifiedCore K hK).fatSize_tendsto_top
  have hinv : Tendsto (fun β => (Real.sqrt (historyBudget β))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hB)
  have herr := hmsosRgMarkedCollectionError_tendsto K hK
  have hsum : Tendsto (fun β => |hmsosRgMarkedCollectionError K hK β| +
      Real.log (historyBudget β) / historyBudget β +
      (Real.sqrt (historyBudget β))⁻¹) atTop (𝓝 0) := by
    have hlog : Tendsto (fun β => Real.log (historyBudget β) /
        historyBudget β) atTop (𝓝 0) := by
      have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hB
      simpa only [Function.comp_def, pow_one, one_mul, add_zero] using hh
    simpa [add_assoc] using (herr.abs).add (hlog.add hinv)
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop (hmsosRgMarkedThreshold K hK)] with β hβ
  simp [hmsosRgMarkedEpsilon, hβ]

/-- The marked fat radius is positive on the admissible temperature range. -/
theorem hmsosRgMarkedRadius_pos
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange) :
    0 < hmsosRgMarkedRadius K hK β := by
  by_cases hh : hmsosRgMarkedThreshold K hK ≤ β
  · have hrad : 0 < historyRadius β := by
      have h := (hmsosRgAdmissible K hK).fatRadius_pos β hβ
      simpa [hmsosRgAdmissible, hmsosRgAssemble] using h
    simpa [hmsosRgMarkedRadius, hh] using
      (div_pos hrad (by norm_num : (0 : ℝ) < 2))
  · simp [hmsosRgMarkedRadius, hh]

/-- The marked fat radius diverges with inverse temperature. -/
theorem hmsosRgMarkedRadius_tendsto
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    Tendsto (hmsosRgMarkedRadius K hK) atTop atTop := by
  have hR : Tendsto historyRadius atTop atTop :=
    (hmsosRgVerifiedCore K hK).fatRadius_tendsto_top
  have hhalf := hR.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  apply hhalf.congr'
  filter_upwards [eventually_ge_atTop (hmsosRgMarkedThreshold K hK)] with β hβ
  simp [hmsosRgMarkedRadius, hβ]

/-- Complete quotient-pattern marked carrier, restricted by the cutoff and the fat-envelope
support (Definition 4.3 [`def:rg-admissible`]). -/
def hmsosRgMarkedFamily (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β : ℝ) (T : RGTorusShape)
    (hT : T ∈ (hmsosRgAdmissible K hK).tori) : Finset (RGTorusPattern T) :=
  Finset.univ.filter (fun P => hmsosRgMarkedThreshold K hK ≤ β ∧
    (hmsosRgAdmissible K hK).torusFat β () T hT P)

/-- Fat class of the HMSOS marked carrier (Definition 4.3 [`def:rg-admissible`]). -/
def hmsosRgMarkedFat (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β : ℝ) (_ξ : Unit) (T : RGTorusShape)
    (hT : T ∈ (hmsosRgAdmissible K hK).tori) (P : RGTorusPattern T) : Prop :=
  hmsosRgMarkedThreshold K hK ≤ β ∧
    (hmsosRgAdmissible K hK).torusFat β () T hT P

/-- Fatness of the quotient envelope is invariant under torus translations. -/
theorem hmsosRgMarkedFat_translation
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (P Q : RGTorusPattern T) (h : rgTorusTranslationRelated T P Q) :
    (hmsosRgAdmissible K hK).torusFat β () T hT P ↔
      (hmsosRgAdmissible K hK).torusFat β () T hT Q := by
  let C := hmsosRgVerifiedCore K hK
  let p := hmsosRgShapePeriods T hT
  have hp := (C.positive (max C.betaThreshold β) (le_max_left _ _)).torus
    T p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_spec T hT).1.1
    (hmsosRgShapePeriods_lattice T hT)
  have hparts := hp.2.1 P Q h
  change HmsosRgAssemblyData.torusFat C β () T hT P ↔
    HmsosRgAssemblyData.torusFat C β () T hT Q
  unfold HmsosRgAssemblyData.torusFat HmsosRgAssemblyData.torusFatEnvelope
  change (hmsosRgRealParts K hK (max C.betaThreshold β)
      (C.radiusTwo _ (le_max_left _ _)) T p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) P).2.2 ≠ 0 ↔
    (hmsosRgRealParts K hK (max C.betaThreshold β)
      (C.radiusTwo _ (le_max_left _ _)) T p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT) Q).2.2 ≠ 0
  rw [hparts]

private theorem hmsosRgMarkedScaleEntropy_le
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (P : RGTorusPattern T)
    (hfat : (hmsosRgAdmissible K hK).torusFat β () T hT P) :
    (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ) ≤
      (hmsosRgAdmissible K hK).shapeConstant *
        Real.sqrt (hmsosRgMarkedSizeConstant K hK) /
          Real.sqrt (historyBudget β) := by
  let D := hmsosRgAdmissible K hK
  have hB : historyBudget β ≤ (rgTorusPatternSize P : ℝ) :=
    D.torus_fat_size β hβ () (by simp [D, hmsosRgAdmissible, hmsosRgAssemble]) T hT P hfat
  have hsize := hmsosRgMarkedSizeConstant_spec K hK T hT P
  have hbound : historyBudget β ≤ hmsosRgMarkedSizeConstant K hK *
      (T.scale : ℝ) ^ 2 := hB.trans hsize
  have hscale : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hM : 0 < hmsosRgMarkedSizeConstant K hK := hmsosRgMarkedSizeConstant_pos K hK
  have hrootB : 0 < historyBudget β := by
    have hβ' : 0 < β := D.beta_positive β hβ
    unfold historyBudget
    positivity
  have hsqrtB : Real.sqrt (historyBudget β) ≤
      Real.sqrt (hmsosRgMarkedSizeConstant K hK) * (T.scale : ℝ) := by
    have hr := Real.sqrt_le_sqrt hbound
    rw [Real.sqrt_mul (le_of_lt hM), Real.sqrt_sq_eq_abs,
      abs_of_nonneg hscale.le] at hr
    exact hr
  have hrootBpos : 0 < Real.sqrt (historyBudget β) := Real.sqrt_pos.mpr hrootB
  have hcorr : D.shapeConstant / (T.scale : ℝ) ≤
      D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK) /
        Real.sqrt (historyBudget β) := by
    apply (div_le_div_iff₀ hscale hrootBpos).2
    have hh := mul_le_mul_of_nonneg_left hsqrtB (D.shapeConstant_pos.le)
    nlinarith
  exact hcorr

private theorem hmsosRgMarkedSupport_mono {T : RGTorusShape}
    (P : RGTorusPattern T) (U : Finset (RGTorusEdgeOrbit T))
    (hPU : P.1 ⊆ U) :
    rgTorusPatternSupport P ⊆ rgTorusEdgeFamilySupport U := by
  intro v hv
  change v ∈ rgTorusEdgeFamilySupport P.1 at hv
  change v ∈ rgTorusEdgeFamilySupport U
  unfold rgTorusEdgeFamilySupport at hv ⊢
  obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp hv
  exact Finset.mem_biUnion.mpr ⟨e, hPU he, hv⟩

/-- The marked outer family is empty when its root or size gate fails. -/
theorem hmsosRgMarkedOuterFilter_eq_empty
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (ξ : Unit) (hξ : ξ ∈ (hmsosRgAdmissible K hK).parameterRange)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T))
    (habsence : x ∉ rgTorusEdgeFamilySupport U ∨
      (U.card : ℝ) < max (s : ℝ) ((hmsosRgAdmissible K hK).fatSize β)) :
    (hmsosRgMarkedFamily K hK β T hT).filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro W hW
  have houter := (Finset.mem_filter.mp hW).2
  have hmember := (Finset.mem_filter.mp hW).1
  have hmark := (Finset.mem_filter.mp hmember).2
  rcases hmark with ⟨hcut, hfat⟩
  have hfatSize := (hmsosRgAdmissible K hK).torus_fat_size β hβ
    ξ hξ T hT W hfat
  have hsupport := hmsosRgMarkedSupport_mono W U houter.2.2
  have hrootU : x ∈ rgTorusEdgeFamilySupport U := hsupport houter.1
  have hWleNat : rgTorusPatternSize W ≤ U.card := Finset.card_le_card houter.2.2
  have hWle : (rgTorusPatternSize W : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hWleNat
  have hs : (s : ℝ) ≤ (U.card : ℝ) := by
    have hsNat : s ≤ rgTorusPatternSize W := houter.2.1
    have hsReal : (s : ℝ) ≤ (rgTorusPatternSize W : ℝ) := by exact_mod_cast hsNat
    exact hsReal.trans hWle
  have hfatU : (hmsosRgAdmissible K hK).fatSize β ≤ (U.card : ℝ) :=
    hfatSize.trans hWle
  have hmax : max (s : ℝ) ((hmsosRgAdmissible K hK).fatSize β) ≤
      (U.card : ℝ) := max_le_iff.mpr ⟨hs, hfatU⟩
  rcases habsence with hnot | hsmall
  · exact hnot hrootU
  · exact (not_lt_of_ge hmax) hsmall

/-- The marked exponential error dominates the base coefficient envelope error. -/
theorem hmsosRgMarkedEpsilon_dominates
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hcut : hmsosRgMarkedThreshold K hK ≤ β)
    (hgood : hmsosRgMarkedGood K hK β) :
    (hmsosRgAdmissible K hK).epsilon β ≤ hmsosRgMarkedEpsilon K hK β := by
  let D := hmsosRgAdmissible K hK
  rcases hgood with ⟨hβ, hB, hζ, hζ1, hthin, hthinA, htail, hinv, hρ, ha, herr⟩
  have hlog : 0 ≤ Real.log (historyBudget β) :=
    Real.log_nonneg ((Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hB)
  have hBpos : 0 < historyBudget β := (Real.exp_pos 1).trans_le hB
  have hlogdiv : 0 ≤ Real.log (historyBudget β) / historyBudget β :=
    div_nonneg hlog hBpos.le
  have hrate : D.epsilon β ≤ hmsosRgMarkedRate K hK β := by
    unfold hmsosRgMarkedRate
    exact le_add_of_nonneg_right (div_nonneg
      (mul_nonneg D.shapeConstant_pos.le
        (Real.sqrt_nonneg (hmsosRgMarkedSizeConstant K hK)))
      (Real.sqrt_nonneg (historyBudget β)))
  have herr' : (hmsosRgAdmissible K hK).epsilon β ≤
      hmsosRgMarkedCollectionError K hK β := by
    unfold hmsosRgMarkedCollectionError markedCollectionError
    have hζ' : 0 ≤ markedDamping (hmsosRgMarkedRate K hK) β := hζ.le
    change D.epsilon β ≤ markedDamping (hmsosRgMarkedRate K hK) β +
      2 * hmsosRgMarkedActivityMajorant K hK β +
      hmsosRgMarkedRate K hK β +
      Real.log (historyBudget β) / historyBudget β +
      Real.log (historyBudget β) / historyBudget β
    nlinarith [hrate, hζ.le, ha, hlogdiv]
  have habs : |hmsosRgMarkedCollectionError K hK β| =
      hmsosRgMarkedCollectionError K hK β := abs_of_nonneg herr
  rw [hmsosRgMarkedEpsilon, if_pos hcut, habs]
  have hlogdiv : 0 ≤ Real.log (historyBudget β) / historyBudget β :=
    div_nonneg hlog hBpos.le
  simpa [add_assoc] using herr'.trans (le_add_of_nonneg_right (add_nonneg hlogdiv
    (inv_nonneg.mpr (Real.sqrt_nonneg (historyBudget β)))))

/-- Unrestricted arbitrary-envelope bound for the marked overlap sum. -/
theorem hmsosRgMarkedOverlapSum_bound
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (hcut : hmsosRgMarkedThreshold K hK ≤ β)
    (hgood : hmsosRgMarkedGood K hK β)
    (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T))
    (hrootU : root ∈ rgTorusEdgeFamilySupport U)
    (hcutoff : max (s : ℝ) ((hmsosRgAdmissible K hK).fatSize β) ≤
      (U.card : ℝ)) :
    rgMarkedOverlapSum (hmsosRgAdmissible K hK) β () T hT
      (hmsosRgMarkedFamily K hK β T hT) root s U ≤
        Real.exp (hmsosRgMarkedEpsilon K hK β * (U.card : ℝ)) := by
  classical
  let D := hmsosRgAdmissible K hK
  have hεMarked := hmsosRgMarkedEpsilon_dominates K hK β hcut hgood
  rcases hgood with ⟨_, hBexp, hζpos, hζ1, hthinHalf, hthinA, htail,
    hinv, hρnonneg, haNonneg, herr⟩
  have hβpos : 0 < β := D.beta_positive β hβ
  have hξ : () ∈ D.parameterRange := by simp [D, hmsosRgAdmissible, hmsosRgAssemble]
  let S := (hmsosRgMarkedFamily K hK β T hT).filter (fun W =>
    root ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧ W.1 ⊆ U)
  by_cases hS : S.Nonempty
  · obtain ⟨W, hW⟩ := hS
    have hWmem := (Finset.mem_filter.mp hW).1
    have hWmark := (Finset.mem_filter.mp hWmem).2
    rcases hWmark with ⟨_, hWfat⟩
    have hcorr := hmsosRgMarkedScaleEntropy_le K hK β hβ T hT W hWfat
    have hfatBudget : D.fatSize β = historyBudget β := by
      simp [D, hmsosRgAdmissible, hmsosRgAssemble]
    let A := (hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)
    let ζ := hmsosRgMarkedDamping K hK β
    let ct := (hmsosRgAdmissible K hK).torusThinEnvelope β () T hT
    let cf := (hmsosRgAdmissible K hK).torusFatEnvelope β () T hT
    let q : RGTorusPattern T → ℝ := fun P => ct P + cf P
    let g : RGTorusPattern T → ℝ := fun P =>
      ct P * Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) + cf P
    have hA : 0 ≤ A := by
      dsimp [A]
      exact mul_nonneg D.c₀_pos.le (Real.rpow_nonneg hβpos.le _)
    have hEρ : D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤
        hmsosRgMarkedRate K hK β := by
      change D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤
        D.epsilon β + D.shapeConstant * Real.sqrt
          (hmsosRgMarkedSizeConstant K hK) / Real.sqrt (historyBudget β)
      have hcorr' : D.shapeConstant / (T.scale : ℝ) ≤
          D.shapeConstant * Real.sqrt (hmsosRgMarkedSizeConstant K hK) /
            Real.sqrt (historyBudget β) := by
        simpa [D] using hcorr
      linarith [hcorr']
    have hεζ : 4 * (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) ≤ ζ := by
      have hmul := mul_le_mul_of_nonneg_left hEρ (by norm_num : (0 : ℝ) ≤ 4)
      dsimp [ζ, hmsosRgMarkedDamping, markedDamping]
      have hinvroot : 0 ≤ (Real.sqrt (historyBudget β))⁻¹ :=
        inv_nonneg.mpr (Real.sqrt_nonneg _)
      linarith
    have hactBound (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
        unrestrictedTorusRootActivity v ct cf A ζ ≤
          hmsosRgMarkedActivityMajorant K hK β := by
      have hact := hmsosRgUnrestrictedRootActivity_le K hK β hβ T hT v ζ
        hζpos hζ1 hεζ hthinHalf hthinA
      have hact' : unrestrictedTorusRootActivity v ct cf A ζ ≤
          2 * Real.exp
              (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 3) +
            4 * ζ⁻¹ * Real.exp (-(ζ * (D.fatSize β)) / 2) := by
        simpa [A, ζ, ct, cf] using hact
      calc
        unrestrictedTorusRootActivity v ct cf A ζ ≤
            2 * Real.exp
                (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 3) +
              4 * ζ⁻¹ * Real.exp (-(ζ * (D.fatSize β)) / 2) := hact'
        _ ≤ 2 * Real.exp (-(A / 3)) +
              4 * Real.sqrt (D.fatSize β) *
                Real.exp (-Real.sqrt (D.fatSize β) / 2) := by
          have htail' : (hmsosRgMarkedDamping K hK β)⁻¹ *
              Real.exp (-(hmsosRgMarkedDamping K hK β * D.fatSize β) / 2) ≤
              Real.sqrt (D.fatSize β) *
                Real.exp (-Real.sqrt (D.fatSize β) / 2) := by
            have ht := htail
            rw [← hfatBudget] at ht
            convert ht using 1 <;> congr 2 <;> ring
          have hh := mul_le_mul_of_nonneg_left htail' (by norm_num : (0 : ℝ) ≤ 4)
          have hh' : 4 * ζ⁻¹ * Real.exp (-(ζ * D.fatSize β) / 2) ≤
              4 * Real.sqrt (D.fatSize β) *
                Real.exp (-Real.sqrt (D.fatSize β) / 2) := by
            calc
              4 * ζ⁻¹ * Real.exp (-(ζ * D.fatSize β) / 2) =
                  4 * (ζ⁻¹ * Real.exp (-(ζ * D.fatSize β) / 2)) := by ring
              _ ≤ 4 * (Real.sqrt (D.fatSize β) *
                    Real.exp (-Real.sqrt (D.fatSize β) / 2)) := hh
              _ = 4 * Real.sqrt (D.fatSize β) *
                    Real.exp (-Real.sqrt (D.fatSize β) / 2) := by ring
          have hthinEq :
              2 * Real.exp
                  (-((hmsosRgAdmissible K hK).c₀ * Real.rpow β (2 / 5)) / 3) =
                2 * Real.exp (-(A / 3)) := by
            apply congrArg (fun z : ℝ => 2 * Real.exp z)
            simp only [A, neg_div]
          rw [hthinEq]
          exact add_le_add le_rfl hh'
        _ ≤ hmsosRgMarkedActivityMajorant K hK β := by
          have hmajorantEq : hmsosRgMarkedActivityMajorant K hK β =
              4 * Real.exp (-(A / 3)) +
                4 * Real.sqrt (D.fatSize β) *
                  Real.exp (-Real.sqrt (D.fatSize β) / 2) := by
            simp [hmsosRgMarkedActivityMajorant, A, D, hmsosRgAdmissible,
              hmsosRgAssemble, hfatBudget]
          rw [hmajorantEq]
          nlinarith [Real.exp_nonneg (-(A / 3))]
    have hqnonneg (P : RGTorusPattern T) : 0 ≤ q P := by
      dsimp [q, ct, cf]
      exact add_nonneg (D.torus_envelopes_nonneg β hβ () hξ T hT P).1
        (D.torus_envelopes_nonneg β hβ () hξ T hT P).2
    have hgnonneg (P : RGTorusPattern T) : 0 ≤ g P := by
      dsimp [g, ct, cf]
      exact add_nonneg (mul_nonneg
        (D.torus_envelopes_nonneg β hβ () hξ T hT P).1 (Real.exp_nonneg _))
        (D.torus_envelopes_nonneg β hβ () hξ T hT P).2
    have hqg (P : RGTorusPattern T) : q P ≤ g P := by
      dsimp [q, g, ct, cf]
      have hct := (D.torus_envelopes_nonneg β hβ () hξ T hT P).1
      have harg : 0 ≤ A * (rgTorusPatternSize P : ℝ) / 2 := by positivity
      have hexp : 1 ≤ Real.exp (A * (rgTorusPatternSize P : ℝ) / 2) :=
        Real.one_le_exp harg
      nlinarith [mul_le_mul_of_nonneg_left hexp hct]
    have hrootActivity : ∀ v : QuotientHexVertex (rgPeriodLattice T.basis),
        (∑ P ∈ (Finset.univ : Finset (RGTorusPattern T)).filter
          (fun P => v ∈ rgTorusPatternSupport P),
          g P * Real.exp (-ζ * (rgTorusPatternSize P : ℝ))) ≤
          hmsosRgMarkedActivityMajorant K hK β := by
      intro v
      simpa [unrestrictedTorusRootActivity, g, ct, cf, A, ζ] using hactBound v
    have hE : 0 ≤ D.epsilon β + D.shapeConstant / (T.scale : ℝ) := by
      have he : 0 < D.epsilon β := D.epsilon_pos β hβ
      have hs : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
      exact add_nonneg he.le (div_nonneg D.shapeConstant_pos.le hs.le)
    have hcount : ∀ m : ℕ,
        (((Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
          root ∈ rgTorusPatternSupport P ∧ P ∈ hmsosRgMarkedFamily K hK β T hT ∧
            rgTorusPatternSize P = m)).card : ℝ) ≤
          Real.exp ((D.epsilon β + D.shapeConstant / (T.scale : ℝ)) * m) := by
      intro m
      let V := rgTorusRootedPatterns T root m (D.torusFat β () T hT)
      let F := (Finset.univ : Finset (RGTorusPattern T)).filter (fun P =>
        root ∈ rgTorusPatternSupport P ∧ P ∈ hmsosRgMarkedFamily K hK β T hT ∧
          rgTorusPatternSize P = m)
      have hsubset : (F : Set (RGTorusPattern T)) ⊆ V := by
        intro P hP
        have hP' := (Finset.mem_filter.mp hP).2
        have hmark := hP'.2.1
        have hfat : D.torusFat β () T hT P := (Finset.mem_filter.mp hmark).2.2
        exact ⟨hP'.2.2, hfat, hP'.1⟩
      have hcard : F.card ≤ V.ncard := by
        have hh := Set.ncard_le_ncard hsubset (Set.toFinite V)
        rw [Set.ncard_coe_finset] at hh
        exact hh
      have hcast : (F.card : ℝ) ≤ (V.ncard : ℝ) := by exact_mod_cast hcard
      exact hcast.trans (D.torus_fat_root_count β hβ () hξ T hT root m)
    have hB : 0 ≤ D.fatSize β := by
      have hb := D.fatSize_lower β hβ
      exact (mul_nonneg D.c₀_pos.le (Real.sqrt_nonneg β)).trans hb
    have hfatBudget : D.fatSize β = historyBudget β := by
      simp [D, hmsosRgAdmissible, hmsosRgAssemble]
    have hBU : D.fatSize β ≤ (U.card : ℝ) := by
      exact (le_max_right (s : ℝ) (D.fatSize β)).trans hcutoff
    have hBexp : Real.exp 1 ≤ D.fatSize β := by
      simpa [hfatBudget] using hBexp
    have houterBound := rgMarkedOverlapSum_le_of_unrestrictedRootActivityAndCount
      q g (hmsosRgMarkedFamily K hK β T hT) root s U (D.fatSize β)
      (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) ζ
      (hmsosRgMarkedActivityMajorant K hK β) hζpos.le haNonneg hE hBexp hBU
      hqnonneg hgnonneg hqg hrootActivity hcount
    have hε := hεMarked
    have hlog : 0 ≤ Real.log (D.fatSize β) / D.fatSize β := by
      apply div_nonneg
      · apply Real.log_nonneg
        have h1 : 1 ≤ D.fatSize β := by
          calc
            (1 : ℝ) ≤ 2 := by norm_num
            _ ≤ Real.exp 1 := Real.exp_one_gt_two.le
            _ ≤ D.fatSize β := hBexp
        exact h1
      · linarith [hBexp, Real.exp_pos (1 : ℝ)]
    rw [hfatBudget] at hlog
    have hrate : D.epsilon β + D.shapeConstant / (T.scale : ℝ) ≤
        hmsosRgMarkedRate K hK β := hEρ
    have htop : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
        (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
        2 * (Real.log (D.fatSize β) / D.fatSize β) ≤
        hmsosRgMarkedCollectionError K hK β +
          Real.log (D.fatSize β) / D.fatSize β := by
      rw [hfatBudget]
      change 4 * hmsosRgMarkedRate K hK β +
          (Real.sqrt (historyBudget β))⁻¹ +
          2 * hmsosRgMarkedActivityMajorant K hK β +
          (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
          2 * (Real.log (historyBudget β) / historyBudget β) ≤
        markedCollectionError (hmsosRgMarkedRate K hK)
          (hmsosRgMarkedActivityMajorant K hK) β +
          Real.log (historyBudget β) / historyBudget β +
          Real.log (historyBudget β) / historyBudget β
      dsimp [markedCollectionError, markedDamping]
      nlinarith [hrate]
    have herr0 : 0 ≤ hmsosRgMarkedCollectionError K hK β := herr
    have hepsExp : hmsosRgMarkedCollectionError K hK β +
        Real.log (D.fatSize β) / D.fatSize β ≤
        hmsosRgMarkedEpsilon K hK β := by
      rw [hmsosRgMarkedEpsilon, if_pos hcut, abs_of_nonneg herr0]
      rw [hfatBudget]
      exact le_add_of_nonneg_right (inv_nonneg.mpr
        (Real.sqrt_nonneg (historyBudget β)))
    have hfinal : ζ + 2 * hmsosRgMarkedActivityMajorant K hK β +
        (D.epsilon β + D.shapeConstant / (T.scale : ℝ)) +
        2 * (Real.log (D.fatSize β) / D.fatSize β) ≤
        hmsosRgMarkedEpsilon K hK β := htop.trans hepsExp
    exact houterBound.trans (Real.exp_le_exp.mpr (by
      exact mul_le_mul_of_nonneg_right hfinal (Nat.cast_nonneg _)))
  · have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    have hsum : rgMarkedOverlapSum D β () T hT
        (hmsosRgMarkedFamily K hK β T hT) root s U = 0 := by
      simp [rgMarkedOverlapSum, S, hzero]
    rw [hsum]
    exact le_of_lt (Real.exp_pos _)

/-- Fat outer envelope for the unrestricted marked overlap estimate
(Definition 4.4 [`def:rg-witness`]). -/
noncomputable def hmsosRgMarkedOverlapFatEnvelope
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (_ξ : Unit) (T : RGTorusShape)
    (hT : T ∈ (hmsosRgAdmissible K hK).tori)
    (root : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (U : Finset (RGTorusEdgeOrbit T)) : ℝ :=
  if hgate : hmsosRgMarkedThreshold K hK ≤ β ∧
      root ∈ rgTorusEdgeFamilySupport U ∧ s ≤ U.card ∧
      (hmsosRgAdmissible K hK).fatSize β ≤ (U.card : ℝ) then
    Real.exp (hmsosRgMarkedEpsilon K hK β * (U.card : ℝ))
  else 0

/-- Increasing the area tolerance preserves quotient fatness. -/
theorem rgIsFatTorusPattern_mono_epsilon
    (T : RGTorusShape) (P : RGTorusPattern T)
    (ε ε' R : {x : ℝ // 0 < x}) (hε : ε.1 ≤ ε'.1)
    (hfat : rgIsFatTorusPattern T P ε R) :
    rgIsFatTorusPattern T P ε' R := by
  unfold rgIsFatTorusPattern at hfat ⊢
  rcases hfat with ⟨Wf, Wb, hW, hballs, harea⟩
  refine ⟨Wf, Wb, hW, hballs, harea.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hε) bot_le

/-- The canonical HMSOS coefficient family satisfies the optional marked-witness
extension of `RGAdmissible`. The marked carrier consists of all nonzero fat-envelope
patterns on the quotient torus; the overlap estimate uses the arbitrary-envelope theorem
on the unrestricted connected partial-matching carrier. -/
noncomputable def hmsosRgMarkedWitnessBounds
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGMarkedWitnessBounds (hmsosRgAdmissible K hK) := by
  classical
  refine {
    marked := fun β _ T hT => hmsosRgMarkedFamily K hK β T hT
    markedThin := fun _ _ _ _ _ => False
    markedFat := hmsosRgMarkedFat K hK
    marked_classified := ?_
    marked_translation_covariant := ?_
    marked_classes_translation_covariant := ?_
    epsilonMarked := hmsosRgMarkedEpsilon K hK
    epsilonMarked_pos := ?_
    epsilonMarked_tendsto_zero := hmsosRgMarkedEpsilon_tendsto K hK
    markedRadius := hmsosRgMarkedRadius K hK
    markedRadius_pos := hmsosRgMarkedRadius_pos K hK
    markedRadius_tendsto_top := hmsosRgMarkedRadius_tendsto K hK
    overlapThinEnvelope := fun _ _ _ _ _ _ _ => 0
    overlapFatEnvelope := hmsosRgMarkedOverlapFatEnvelope K hK
    overlap_envelope_nonneg := ?_
    overlap_bound := ?_
    overlap_thin_bound := ?_
    overlap_fat_bound := ?_
    overlap_envelopes_vanish := ?_
    overlap_thin_root_count := ?_
    overlap_fat_size := ?_
    overlap_fat_shape := ?_
    overlap_fat_root_count := ?_ }
  · intro β ξ T hT P hP
    right
    exact (Finset.mem_filter.mp hP).2
  · intro β ξ T hT P Q hPQ
    simp only [hmsosRgMarkedFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_congr_right fun _ =>
      hmsosRgMarkedFat_translation K hK β T hT P Q hPQ
  · intro β ξ T hT P Q hPQ
    constructor
    · simp
    · simp [hmsosRgMarkedFat, hmsosRgMarkedFat_translation K hK β T hT P Q hPQ]
  · exact hmsosRgMarkedEpsilon_pos K hK
  · intro β hβ ξ hξ T hT root s U hU
    constructor
    · simp
    · by_cases hgate : hmsosRgMarkedThreshold K hK ≤ β ∧
        root ∈ rgTorusEdgeFamilySupport U ∧ s ≤ U.card ∧
        (hmsosRgAdmissible K hK).fatSize β ≤ (U.card : ℝ)
      · simp [hmsosRgMarkedOverlapFatEnvelope, hgate]
        positivity
      · simp [hmsosRgMarkedOverlapFatEnvelope, hgate]
  · intro β hβ ξ hξ T hT root s U hU
    by_cases hcut : hmsosRgMarkedThreshold K hK ≤ β
    · have hgood := hmsosRgMarkedThreshold_spec K hK β hcut
      by_cases hroot : root ∈ rgTorusEdgeFamilySupport U
      · by_cases hsize : max (s : ℝ)
          ((hmsosRgAdmissible K hK).fatSize β) ≤ (U.card : ℝ)
        · have hsNat : s ≤ U.card := by
            exact_mod_cast (le_trans (le_max_left (s : ℝ) _) hsize)
          have hfatSize : (hmsosRgAdmissible K hK).fatSize β ≤ (U.card : ℝ) :=
            (le_max_right (s : ℝ) _).trans hsize
          have hbound := hmsosRgMarkedOverlapSum_bound K hK β hβ hcut hgood
            T hT root s U hroot hsize
          simpa [hmsosRgMarkedOverlapFatEnvelope, hcut, hroot, hsNat, hfatSize] using hbound
        · have houter := hmsosRgMarkedOuterFilter_eq_empty K hK β hβ T hT ξ hξ
            root s U (Or.inr (lt_of_not_ge hsize))
          have hsum : rgMarkedOverlapSum (hmsosRgAdmissible K hK) β ξ T hT
              (hmsosRgMarkedFamily K hK β T hT) root s U = 0 := by
            simp [rgMarkedOverlapSum, houter]
          rw [hsum]
          have hgate : ¬ (hmsosRgMarkedThreshold K hK ≤ β ∧
              root ∈ rgTorusEdgeFamilySupport U ∧ s ≤ U.card ∧
              (hmsosRgAdmissible K hK).fatSize β ≤ (U.card : ℝ)) := by
            rintro ⟨_, _, hs, hfatSize⟩
            apply hsize
            exact max_le_iff.mpr ⟨by exact_mod_cast hs, hfatSize⟩
          simp [hmsosRgMarkedOverlapFatEnvelope, hgate]
      · have houter := hmsosRgMarkedOuterFilter_eq_empty K hK β hβ T hT ξ hξ
          root s U (Or.inl hroot)
        have hsum : rgMarkedOverlapSum (hmsosRgAdmissible K hK) β ξ T hT
            (hmsosRgMarkedFamily K hK β T hT) root s U = 0 := by
          simp [rgMarkedOverlapSum, houter]
        rw [hsum]
        have hgate : ¬ (hmsosRgMarkedThreshold K hK ≤ β ∧
            root ∈ rgTorusEdgeFamilySupport U ∧ s ≤ U.card ∧
            (hmsosRgAdmissible K hK).fatSize β ≤ (U.card : ℝ)) := by
          rintro ⟨_, hroot', _, _⟩
          exact hroot hroot'
        simp [hmsosRgMarkedOverlapFatEnvelope, hgate]
    · have hfamily : hmsosRgMarkedFamily K hK β T hT = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro P hP
        exact hcut ((Finset.mem_filter.mp hP).2.1)
      have hsum : rgMarkedOverlapSum (hmsosRgAdmissible K hK) β ξ T hT
          (hmsosRgMarkedFamily K hK β T hT) root s U = 0 := by
        simp [rgMarkedOverlapSum, hfamily]
      rw [hsum]
      simp [hmsosRgMarkedOverlapFatEnvelope, hcut]
  · intro β hβ ξ hξ T hT root s U hU
    simp
    positivity
  · intro β hβ ξ hξ T hT root s U hU
    by_cases hgate : hmsosRgMarkedThreshold K hK ≤ β ∧
      root ∈ rgTorusEdgeFamilySupport U ∧ s ≤ U.card ∧
      (hmsosRgAdmissible K hK).fatSize β ≤ (U.card : ℝ)
    · simp [hmsosRgMarkedOverlapFatEnvelope, hgate]
    · simp [hmsosRgMarkedOverlapFatEnvelope, hgate]
      positivity
  · intro β hβ ξ hξ T hT x s U hU habsence
    rcases habsence with hx | hsize
    · simp [hmsosRgMarkedOverlapFatEnvelope, hx]
    · have hnot : ¬ (hmsosRgMarkedThreshold K hK ≤ β ∧
        x ∈ rgTorusEdgeFamilySupport U ∧ s ≤ U.card ∧
        (hmsosRgAdmissible K hK).fatSize β ≤ (U.card : ℝ)) := by
        rintro ⟨_, _, hs, hfatSize⟩
        exact (not_le_of_gt hsize) (max_le_iff.mpr ⟨by exact_mod_cast hs, hfatSize⟩)
      simp [hmsosRgMarkedOverlapFatEnvelope, hnot]
  · intro β hβ ξ hξ T hT root m
    simp [rgTorusRootedPatterns]
    exact pow_nonneg (hmsosRgAdmissible K hK).C₀_pos.le m
  · intro β hβ ξ hξ T hT P hP
    have hmember := (Finset.mem_filter.mp hP).2
    have hfat := hmember.2
    exact (hmsosRgAdmissible K hK).torus_fat_size β hβ ξ hξ T hT P hfat
  · intro β hβ ξ hξ T hT P hP hmarkedFat
    have hmember := (Finset.mem_filter.mp hP).2
    have hcut := hmember.1
    have hfat := hmember.2
    have hgood := hmsosRgMarkedThreshold_spec K hK β hcut
    have hε := hmsosRgMarkedEpsilon_dominates K hK β hcut hgood
    have hgeom := (hmsosRgAdmissible K hK).torus_fat_shape β hβ ξ hξ T hT P hfat
    have hmono := rgIsFatTorusPattern_mono_epsilon T P
      ⟨(hmsosRgAdmissible K hK).epsilon β,
        (hmsosRgAdmissible K hK).epsilon_pos β hβ⟩
      ⟨hmsosRgMarkedEpsilon K hK β,
        hmsosRgMarkedEpsilon_pos K hK β hβ⟩
      ⟨(hmsosRgAdmissible K hK).fatRadius β / 2,
        div_pos ((hmsosRgAdmissible K hK).fatRadius_pos β hβ) (by norm_num)⟩
      hε hgeom
    simpa [hmsosRgMarkedRadius, hcut, hmsosRgAdmissible, hmsosRgAssemble] using hmono
  · intro β hβ ξ hξ T hT root m
    by_cases hcut : hmsosRgMarkedThreshold K hK ≤ β
    · have hε := hmsosRgMarkedEpsilon_dominates K hK β hcut
        (hmsosRgMarkedThreshold_spec K hK β hcut)
      have hsubset :
          rgTorusRootedPatterns T root m (fun P =>
            P ∈ hmsosRgMarkedFamily K hK β T hT ∧
              hmsosRgMarkedFat K hK β ξ T hT P) ⊆
          rgTorusRootedPatterns T root m
            ((hmsosRgAdmissible K hK).torusFat β ξ T hT) := by
        intro P hP
        rcases hP with ⟨hm, ⟨_, hmarkedFat⟩, hr⟩
        exact ⟨hm, hmarkedFat.2, hr⟩
      have hcard := Set.ncard_le_ncard hsubset
        (Set.toFinite (rgTorusRootedPatterns T root m
          ((hmsosRgAdmissible K hK).torusFat β ξ T hT)))
      have hcardR :
          ((rgTorusRootedPatterns T root m (fun P =>
            P ∈ hmsosRgMarkedFamily K hK β T hT ∧
              hmsosRgMarkedFat K hK β ξ T hT P)).ncard : ℝ) ≤
            (rgTorusRootedPatterns T root m
              ((hmsosRgAdmissible K hK).torusFat β ξ T hT)).ncard := by
        exact_mod_cast hcard
      have hbase := (hmsosRgAdmissible K hK).torus_fat_root_count β hβ ξ hξ T hT root m
      have hrate : (hmsosRgAdmissible K hK).epsilon β +
          (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ) ≤
        hmsosRgMarkedEpsilon K hK β +
          (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ) := by
        nlinarith [hε]
      have hexp := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg m))
      have hbase' : (rgTorusRootedPatterns T root m
          ((hmsosRgAdmissible K hK).torusFat β ξ T hT)).ncard ≤
          Real.exp (((hmsosRgAdmissible K hK).epsilon β +
            (hmsosRgAdmissible K hK).shapeConstant / (T.scale : ℝ)) * (m : ℝ)) := by
        convert hbase using 1 <;> congr 1 <;> ring
      exact hcardR.trans (hbase'.trans hexp)
    · have hfamily : hmsosRgMarkedFamily K hK β T hT = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro P hP
        exact hcut ((Finset.mem_filter.mp hP).2.1)
      simp [rgTorusRootedPatterns, hfamily]
      positivity

/-!
### Statement — `hmsosRgMarkedWitnessBounds`

Lean statement, verbatim:

```lean
noncomputable def hmsosRgMarkedWitnessBounds
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    RGMarkedWitnessBounds (hmsosRgAdmissible K hK)
```

The `marked` field is the complete quotient-pattern carrier restricted to the cutoff and fat
support; `markedThin` is empty and `markedFat` is the cutoff-filtered HMSOS fat predicate.
The exponential overlap bound is obtained from the unrestricted arbitrary-envelope estimate,
including both thin and fat inner families and the six-class union geometry.

* Compact slope range and canonical coefficients: `K`, `hK`, and the instance parameter
  `hmsosRgAdmissible K hK`.
* Marked family, classification, and translation covariance: `marked`, `markedThin`,
  `markedFat`, `marked_classified`, `marked_translation_covariant`, and
  `marked_classes_translation_covariant`.
* Vanishing error and diverging fat radius: `epsilonMarked`, its positivity and limit fields,
  `markedRadius`, its positivity and limit fields.
* Rooted overlap and its two envelope clauses: `overlapThinEnvelope`, `overlapFatEnvelope`,
  `overlap_envelope_nonneg`, `overlap_bound`, `overlap_thin_bound`, `overlap_fat_bound`, and
  `overlap_envelopes_vanish`.
* Rooted thin/fat counts, minimum fat size, and quotient fat geometry:
  `overlap_thin_root_count`, `overlap_fat_root_count`, `overlap_fat_size`, and
  `overlap_fat_shape`.

This instance chooses the fat-envelope-supported quotient family. Its thin outer class is empty;
the nontrivial thin/fat split used in `overlap_bound` is the canonical pair of coefficient
envelopes on the unrestricted inner carrier.
-/

end
end TiltedIsing.Impl.RG
end
