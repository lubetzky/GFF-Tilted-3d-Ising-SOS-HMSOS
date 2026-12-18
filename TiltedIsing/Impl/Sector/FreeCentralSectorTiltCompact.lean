-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorWeightCoordinates
public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaComparison

import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Topology.MetricSpace.Thickening

/-! # A common compact density set for the shifted Fourier products -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped BigOperators Classical Matrix

noncomputable section

/-- The liquid region is open in the two nonconstant coefficients. -/
theorem isOpen_freeSectorLiquidPairDomain : IsOpen freeSectorLiquidPairDomain :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_const (continuous_fst.add continuous_snd)).inter
        ((isOpen_lt continuous_fst (continuous_const.add continuous_snd)).inter
          (isOpen_lt continuous_snd (continuous_const.add continuous_fst)))))

/-- The density is continuous in the positive liquid weights. -/
theorem continuous_freeSectorLiquidPairDensity : Continuous freeSectorLiquidPairDensity := by
  let L := ↥freeSectorLiquidPairDomain
  let b (p : L) := p.1.1
  let c (p : L) := p.1.2
  let m (p : L) := max 1 (max (b p) (c p))
  have hb : Continuous b := continuous_subtype_val.fst
  have hc : Continuous c := continuous_subtype_val.snd
  have hm : Continuous m := continuous_const.max (hb.max hc)
  have hm0 (p : L) : m p ≠ 0 := (zero_lt_one.trans_le (le_max_left _ _)).ne'
  let a' (p : L) := 1 / m p
  let b' (p : L) := b p / m p
  let c' (p : L) := c p / m p
  have ha' : Continuous a' := continuous_const.div hm hm0
  have hb' : Continuous b' := hb.div hm hm0
  have hc' : Continuous c' := hc.div hm hm0
  have hd₁ (p : L) : 2 * a' p * b' p ≠ 0 := by
    change 2 * (freeSectorLiquidPairWeights p).a * (freeSectorLiquidPairWeights p).b ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) (freeSectorLiquidPairWeights p).a_pos.ne')
      (freeSectorLiquidPairWeights p).b_pos.ne'
  have hd₂ (p : L) : 2 * a' p * c' p ≠ 0 := by
    change 2 * (freeSectorLiquidPairWeights p).a * (freeSectorLiquidPairWeights p).c ≠ 0
    exact mul_ne_zero (mul_ne_zero (by norm_num) (freeSectorLiquidPairWeights p).a_pos.ne')
      (freeSectorLiquidPairWeights p).c_pos.ne'
  have h₁ : Continuous (fun p : L => liquidRootAngle₁ (freeSectorLiquidPairWeights p)) :=
    Real.continuous_arccos.comp
      (((hc'.pow 2).sub (ha'.pow 2) |>.sub (hb'.pow 2)).div
        ((continuous_const.mul ha').mul hb') hd₁)
  have h₂ : Continuous (fun p : L => liquidRootAngle₂ (freeSectorLiquidPairWeights p)) :=
    Real.continuous_arccos.comp
      (((hb'.pow 2).sub (ha'.pow 2) |>.sub (hc'.pow 2)).div
        ((continuous_const.mul ha').mul hc') hd₂)
  apply Continuous.subtype_mk
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact ((h₁.add h₂).sub continuous_const).div_const _
  · exact (continuous_const.sub h₂).div_const _
  · exact (continuous_const.sub h₁).div_const _

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Given the original compact set,
one compact set contains representations of all the tilted weights at
large sizes. The new compact set and size threshold precede the torus,
original density and tilt in the unit ball. -/
theorem freeSector_exists_compact_tiltedDensity (K : Set OpenDensitySimplex)
    (hK : IsCompact K) (H : ℝ) :
    ∃ K' : Set OpenDensitySimplex, IsCompact K' ∧ ∃ N₀ : ℕ,
      ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
        ∀ ρ ∈ K, ∀ t : ℝ × ℝ, ‖t‖ ≤ 1 →
          ∃ ρ' ∈ K', freeWeights ρ' = freeSectorTiltedWeights T ρ t := by
  let B (ρ : OpenDensitySimplex) : ℝ × ℝ := (freeWeights ρ 1, freeWeights ρ 2)
  have hB : Continuous B :=
    (Transfer.continuous_freeWeights 1).prodMk (Transfer.continuous_freeWeights 2)
  let J := B '' K
  have hJ : IsCompact J := hK.image hB
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  let W (x : X) : ℝ × ℝ := (x.1.1 * Real.exp x.2.1, x.1.2 * Real.exp x.2.2)
  have hW : Continuous W :=
    (continuous_fst.fst.mul (Real.continuous_exp.comp continuous_snd.fst)).prodMk
      (continuous_fst.snd.mul (Real.continuous_exp.comp continuous_snd.snd))
  let U : Set X := W ⁻¹' freeSectorLiquidPairDomain
  have hU : IsOpen U := isOpen_freeSectorLiquidPairDomain.preimage hW
  let A : Set X := J ×ˢ ({0} : Set (ℝ × ℝ))
  have hA : IsCompact A := hJ.prod isCompact_singleton
  have hsub : A ⊆ U := by
    rintro ⟨p, u⟩ ⟨hp, hu⟩
    obtain rfl : u = 0 := hu
    obtain ⟨ρ, _, rfl⟩ : p ∈ B '' K := hp
    have htri := freeSectorWeights_triangle ρ
    change W (B ρ, 0) ∈ freeSectorLiquidPairDomain
    simp only [W, B, Prod.fst_zero, Prod.snd_zero, Real.exp_zero, mul_one,
      freeSectorLiquidPairDomain, Set.mem_ofPred_eq]
    exact ⟨Transfer.freeWeights_positive ρ 1, Transfer.freeWeights_positive ρ 2, htri⟩
  obtain ⟨δ, hδ, hthick⟩ := hA.exists_cthickening_subset_open hU hsub
  let S : Set X := J ×ˢ Metric.closedBall 0 δ
  haveI shiftedDomainCompact : CompactSpace S := isCompact_iff_compactSpace.mp
    (hJ.prod (isCompact_closedBall _ _))
  have hWS : ∀ x : S, W x.1 ∈ freeSectorLiquidPairDomain := by
    rintro ⟨⟨p, u⟩, hp, hu⟩
    change (p, u) ∈ U
    apply hthick (Metric.mem_cthickening_of_dist_le (p, u) (p, 0) δ A
      ⟨hp, Set.mem_singleton _⟩ ?_)
    simpa only [Prod.dist_eq, dist_self, max_le_iff, Metric.mem_closedBall] using
      (show 0 ≤ δ ∧ dist u 0 ≤ δ from ⟨hδ.le, hu⟩)
  let F (x : S) := freeSectorLiquidPairDensity ⟨W x.1, hWS x⟩
  have hF : Continuous F := continuous_freeSectorLiquidPairDensity.comp
    ((hW.comp continuous_subtype_val).subtype_mk hWS)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * H / δ)
  refine ⟨Set.range F, isCompact_range hF, N₀, fun T hN hT ρ hρ t ht => ?_⟩
  let u := (freeSectorLogWeightTilt T t 1, freeSectorLogWeightTilt T t 2)
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hN' : (N₀ : ℝ) ≤ (T.scale : ℝ) := by exact_mod_cast hN
  have hsmall : 2 * (H / (T.scale : ℝ)) ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ hn]
    have h := (div_lt_iff₀ hδ).mp (hN₀.trans_le hN')
    linarith
  have hH : 0 ≤ H / (T.scale : ℝ) :=
    (abs_nonneg _).trans (torusCut_inverse_bounds T H hT).1
  have habs (i : Fin 3) : |freeSectorLogWeightTilt T t i| ≤ δ :=
    (freeSectorLogWeightTilt_abs_le T H hT t i).trans
      ((mul_le_of_le_one_right (by positivity) ht).trans hsmall)
  have hu : u ∈ Metric.closedBall (0 : ℝ × ℝ) δ := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff]
    simpa only [Real.norm_eq_abs] using And.intro (habs 1) (habs 2)
  let x : S := ⟨(B ρ, u), ⟨ρ, hρ, rfl⟩, hu⟩
  refine ⟨F x, ⟨x, rfl⟩, ?_⟩
  change freeWeights (freeSectorLiquidPairDensity ⟨W x.1, hWS x⟩) = _
  rw [freeSectorLiquidPairDensity_weights]
  ext i
  fin_cases i
  · simp [freeSectorTiltedWeights, freeSectorLogWeightTilt, show freeWeights ρ 0 = 1 from rfl]
  · rfl
  · rfl

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The normalized tilted partition is
approximated by the sum of theta products at the shifted density, uniformly
in the original density, torus and unit-ball tilt. The error refers to the
bulk pressure at the shifted weights. -/
def FreeSectorTiltedThetaAssemblyStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ H ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ t : ℝ × ℝ, ‖t‖ ≤ 1 →
        ∃ ρ' : OpenDensitySimplex, freeWeights ρ' = freeSectorTiltedWeights T ρ t ∧
          |Real.exp (-(freeSectorVolume T * freeSectorPressure ρ')) *
              freeSectorTiltedPartition T ρ t -
            (∑ τ : TorusParityClass, freeSectorThetaProduct T ρ' (freeSectorParityTwist τ)) / 2| ≤ ε

/-- Combining the full character comparison with the exact four-term
identity gives the uniform normalized partition comparison after tilting. -/
theorem freeSectorTiltedThetaAssemblyStatement_of_thetaComparison
    (hθ : FreeSectorThetaComparisonStatement) : FreeSectorTiltedThetaAssemblyStatement := by
  intro K hK H ε hε
  obtain ⟨K', hK', N₁, hKtilt⟩ := freeSector_exists_compact_tiltedDensity K hK H
  obtain ⟨N₂, hΘ⟩ := hθ K' hK' H (ε / 2) (by positivity)
  obtain ⟨N₃, hZ⟩ := freeSectorTiltedPartition_eq_half_sum_gridNorm K hK H
  refine ⟨max (max N₁ N₂) N₃, fun T hN hT ρ hρ t ht => ?_⟩
  have hN₁ : N₁ ≤ (T.scale : ℕ) := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN₂ : N₂ ≤ (T.scale : ℕ) := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  obtain ⟨ρ', hρ', hw⟩ := hKtilt T hN₁ hT ρ hρ t ht
  have hp := hZ T ((le_max_right _ _).trans hN) hT ρ hρ t ht
  refine ⟨ρ', hw, ?_⟩
  have hsymbol (z : Circle × Circle) :
    freeSectorWeightedGridSymbol (fun i => (freeSectorTiltedWeights T ρ t i : ℂ)) z =
      freeSectorGridSymbol ρ' z := by
    rw [← hw]
    rfl
  simp_rw [hsymbol] at hp
  rw [hp]
  rw [← mul_div_assoc, Finset.mul_sum, ← sub_div, ← Finset.sum_sub_distrib, abs_div]
  change |(∑ τ : TorusParityClass,
    (freeSectorNormalizedGridProduct T ρ' (freeSectorParityTwist τ) -
      freeSectorThetaProduct T ρ' (freeSectorParityTwist τ)))| / |(2 : ℝ)| ≤ ε
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine div_le_iff₀ (by norm_num : (0 : ℝ) < 2) |>.mpr ?_
  calc
    _ ≤ ∑ τ : TorusParityClass, |freeSectorNormalizedGridProduct T ρ' (freeSectorParityTwist τ) -
        freeSectorThetaProduct T ρ' (freeSectorParityTwist τ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _τ : TorusParityClass, ε / 2 :=
      Finset.sum_le_sum fun τ _ => hΘ T hN₂ hT ρ' hρ' (freeSectorParityTwist τ)
    _ = ε * 2 := by simp [Fintype.card_prod]; ring

end

end TiltedIsing.Impl.RG

end
