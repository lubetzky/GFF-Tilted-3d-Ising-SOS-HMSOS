-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledWideOrdinaryBudget
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledOmittedWickSupport
import TiltedIsing.Impl.RG.Elementary
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import Mathlib.Tactic

/-! # Summing signed winding lifts over outgoing words and orders -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter Lozenge

/-- A summable weighted lift mass bounds every finite prefix of the signed
outgoing rows. The weights are indexed by the same outgoing word on both
sides, so the sum charges each lift at its own output (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_windingPrefix_le_of_commonLiftMass
    {Q : Type*} [Fintype Q] {I : Type*}
    (W : Q → ℝ) (hW : ∀ q, 0 < W q) (row : ℕ → Q → ℂ)
    (lift : ℕ → Q → I → ℂ)
    (hCommonLift : ∀ r q, row r q = ∑' i, lift r q i)
    (hMass : Summable (fun p : (ℕ × Q) × I => W p.1.2 * ‖lift p.1.1 p.1.2 p.2‖)) :
    ∀ R : ℕ, (∑ r ∈ Finset.range R, ∑ q, W q * ‖row r q‖) ≤
      ∑' p : (ℕ × Q) × I, W p.1.2 * ‖lift p.1.1 p.1.2 p.2‖ := by
  classical
  let f (p : (ℕ × Q) × I) := W p.1.2 * ‖lift p.1.1 p.1.2 p.2‖
  let g (p : ℕ × Q) := ∑' i, f (p, i)
  change Summable f at hMass
  have hNonneg (p : (ℕ × Q) × I) : 0 ≤ f p := mul_nonneg (hW p.1.2).le (norm_nonneg _)
  obtain ⟨hFibre, hg⟩ := (summable_prod_of_nonneg hNonneg).mp hMass
  have hRow (r q) : W q * ‖row r q‖ ≤ g (r, q) := by
    have hAbs : Summable (fun i => ‖lift r q i‖) := by
      have h := (hFibre (r, q)).mul_left (W q)⁻¹
      simpa only [f, ← mul_assoc, inv_mul_cancel₀ (hW q).ne', one_mul] using h
    rw [hCommonLift r q]
    exact (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hAbs) (hW q).le).trans_eq
      tsum_mul_left.symm
  intro R
  calc
    _ ≤ ∑ r ∈ Finset.range R, ∑ q, g (r, q) :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun q _ => hRow r q
    _ = ∑ p ∈ (Finset.range R).product Finset.univ, g p := (Finset.sum_product ..).symm
    _ ≤ ∑' p, g p := hg.sum_le_tsum _ (fun p _ => tsum_nonneg fun i => hNonneg (p, i))
    _ = ∑' p, f p := hMass.tsum_prod.symm

/-- After the retained lift slices are counted at fixed Taylor order,
the packing bound and the arity reserve sum the actual signed prefix.
The common-lift identity keeps the physical amplitude and the outgoing
word attached to each coefficient (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_windingPrefix_le_of_commonLift_and_countedTaylor
    {Q E : Type*} [Fintype Q] [Fintype E]
    (W : Q → ℝ) (hW : ∀ q, 0 < W q) (a : E → ℂ)
    {u θ Λ b R₀ radius ε : ℝ} (hu : 0 ≤ u) (hθ : 0 < θ) (hΛ : 0 ≤ Λ)
    (hb : 0 ≤ b) (hR : 0 < R₀) (hr : 0 ≤ radius) (hPack : (Fintype.card E : ℝ) * radius ≤ R₀ / 2)
    (hε : 0 ≤ ε) (hSmall : Λ * (u + θ * b) ≤ 1 / 2) (ha : ∀ e, ‖a e‖ ≤ radius)
    (row : ℕ → Q → ℂ) (coef : (m : ℕ) → (Fin m → E) → ℕ → Q → ℂ)
    (hCommonLift : ∀ r q, row r q =
      ∑' m : ℕ, ∑ e : Fin (m + 1) → E, (∏ i, a (e i)) * coef (m + 1) e r q)
    (hCount : ∀ r m (e : Fin (m + 1) → E), (∑ q, W q * ‖coef (m + 1) e r q‖) ≤
      ε * (sampledOmitted_countedArityFactor (r + 1) Λ *
        sourceRGFixedMarkAllocationRow θ u (fun k => b / R₀ ^ k) (r + 1) (m + 1))) :
    ∀ R : ℕ, (∑ r ∈ Finset.range R, ∑ q, W q * ‖row r q‖) ≤ ε * (6 * b) := by
  classical
  let mass (m : ℕ) (e : Fin m → E) (p : Σ _ : ℕ, Q) := W p.2 * ‖coef m e p.1 p.2‖
  obtain ⟨hS, hTotal⟩ := sampledOmitted_wickSupport_le_of_allocation
    hu hθ hΛ hb hR hr hPack hε hSmall mass (fun _ _ p => mul_nonneg (hW p.2).le (norm_nonneg _)) (by
      intro r m e
      refine ⟨(hasSum_fintype _).summable, ?_⟩
      rw [tsum_fintype]
      exact hCount r m e)
  let L (p : (ℕ × Q) × ℕ) :=
    (∑ e : Fin (p.2 + 1) → E, W p.1.2 * ‖coef (p.2 + 1) e p.1.1 p.1.2‖) * radius ^ (p.2 + 1)
  let index := Equiv.prodCongr (Equiv.sigmaEquivProd ℕ Q) (Equiv.refl ℕ)
  have hL : Summable L := index.summable_iff.mp hS
  have hLTotal : (∑' p, L p) ≤ ε * (6 * b) :=
    (index.tsum_eq L).symm.trans_le hTotal
  let f (r : ℕ) (q : Q) (m : ℕ) :=
    ∑ e : Fin (m + 1) → E, (∏ i, a (e i)) * coef (m + 1) e r q
  have hDom (p : (ℕ × Q) × ℕ) : W p.1.2 * ‖f p.1.1 p.1.2 p.2‖ ≤ L p := by
    let r := p.1.1
    let q := p.1.2
    let m := p.2 + 1
    have hProd (e : Fin m → E) : ‖∏ i, a (e i)‖ ≤ radius ^ m := by
      rw [norm_prod]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (a (e i)))
          (fun i _ => ha (e i))
    calc
      _ ≤ W q * ∑ e : Fin m → E, ‖(∏ i, a (e i)) * coef m e r q‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hW q).le
      _ = ∑ e : Fin m → E, W q * ‖(∏ i, a (e i)) * coef m e r q‖ := Finset.mul_sum ..
      _ ≤ ∑ e : Fin m → E, (W q * ‖coef m e r q‖) * radius ^ m := by
        apply Finset.sum_le_sum
        intro e _
        rw [norm_mul, mul_comm ‖∏ i, a (e i)‖, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left (hProd e) (mul_nonneg (hW q).le (norm_nonneg _))
      _ = L p := (Finset.sum_mul ..).symm
  have hF := hL.of_nonneg_of_le (fun p => mul_nonneg (hW p.1.2).le (norm_nonneg _)) hDom
  intro R
  exact (hmsosSampledShell_windingPrefix_le_of_commonLiftMass W hW row f hCommonLift hF R).trans
    ((hF.tsum_le_tsum hDom hL).trans hLTotal)

/-- The growth of the fixed-source inputs leaves the three-quarter
shell weight after multiplication by their physical shell scale. -/
theorem hmsosSampledShell_fixedMarkGrowth_le_dyadicWeight
    (D : InfraredShellData) {g : ℝ} (hg : 0 ≤ g) (hGrowth : g ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (j : ℕ) : infraredScale D j * g ^ j ≤ D.dStar.val * dyadicWeight (3 / 4) j := by
  have hPow : g ^ j ≤ Real.exp ((j : ℝ) * (Real.log 2 * (1 / 4))) := by
    calc
      _ ≤ ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ j := pow_le_pow_left₀ hg hGrowth j
      _ = _ := by
        rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_nat_mul]
  have hScale : infraredScale D j = D.dStar.val * Real.exp (-((j : ℝ) * Real.log 2)) := by
    unfold infraredScale
    rw [div_eq_mul_inv, Real.exp_neg, Real.exp_nat_mul, Real.exp_log zero_lt_two]
  rw [hScale, mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hPow (Real.exp_nonneg _)) D.dStar.property.le).trans_eq ?_
  unfold dyadicWeight
  rw [← Real.exp_add]
  congr 2
  ring

/-- A winding injection estimated at the incoming scale can be charged
to the recurrence at its successor scale with a fixed factor. -/
theorem hmsosSampledShell_windingRate_le_successor
    (D : InfraredShellData) (j : ℕ) {N c : ℝ} (hN : 0 ≤ N) (hc : 0 ≤ c) :
    dyadicWeight (3 / 4) j * Real.exp (-c * Real.sqrt (N * infraredScale D j)) ≤
      Real.exp ((3 / 4 : ℝ) * Real.log 2) *
        dyadicSourceTerm (3 / 4) c (N * D.dStar.val) (j + 1) := by
  have hScale : dyadicScale (j + 1) * (N * D.dStar.val) = N * infraredScale D (j + 1) := by
    rw [dyadicScale_eq_rpow, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      infraredScale, div_eq_mul_inv]
    ring
  have hSucc : infraredScale D (j + 1) ≤ infraredScale D j := by
    exact jetKernelOneStep_scale_antitone D (Nat.le_succ j)
  have hExp : Real.exp (-c * Real.sqrt (N * infraredScale D j)) ≤
      Real.exp (-c * Real.sqrt (N * infraredScale D (j + 1))) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hSucc hN)) (neg_nonpos.mpr hc))
  have hWeight : dyadicWeight (3 / 4) j =
      Real.exp ((3 / 4 : ℝ) * Real.log 2) * dyadicWeight (3 / 4) (j + 1) := by
    unfold dyadicWeight
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  unfold dyadicSourceTerm
  rw [hScale, ← mul_assoc, ← hWeight]
  exact mul_le_mul_of_nonneg_left hExp (Real.exp_nonneg _)

/-- At any certified family the line cost for ordinary children can be
chosen independently of the marked point cost. The normalized positive
mass stays below the arity threshold even with a stopped image factor
whose product with the incoming shell weight is at most two
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.windingArityAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    let C := h.data
    let cGram := max C.data.C.cΓ C.wideCalc.cΓ
    let integral := C.wideCalc.c₁ / cGram
    ∃ βArity : ℝ,
      ∀ (β : ℝ) (hlarge : B.β₀ ≤ β), βArity ≤ β →
      ∀ hβ ξ hξ w hw j,
        let Q := B.bulk β hlarge hβ ξ hξ w hw
        let D := Q.cutoff
        let s := infraredScale D.shell j
        let U := sourceRGSourceFreeInput D Q.matched.normalizedShells
          Q.matched.prescribedHistory Q.matched.initialInteraction j
        let u := (U.normAt C.reserve.κ.val C.reserve.ρ.val s).toReal
        let marked := C.reserve.growth.val ^ j * C.reserve.B.val
        U.FiniteAt C.reserve.κ.val C.reserve.ρ.val s ∧
          s * marked ≤ (C.reserve.dmax.val * C.reserve.B.val) * dyadicWeight (3 / 4) j ∧
          ∀ (factor : ℝ), 0 ≤ factor → dyadicWeight (3 / 4) j * factor ≤ 2 →
            let point := (C.widePoint.val / cGram) * factor
            let θ := s * point / integral
            integral * (u + θ * marked) ≤ 1 / 2 := by
  intro C cGram integral
  have hGram : 0 < cGram := C.wideCalc.cΓ_pos.trans_le (le_max_right _ _)
  have hInt : 0 < integral := div_pos C.wideCalc.c₁_pos hGram
  obtain ⟨Kord, βOrd, hK, hOrd⟩ := h.ordinaryAt
  have hTarget : 0 < 1 / (4 * (integral * Kord)) := by positivity
  obtain ⟨βSmall, hSmall⟩ := eventually_atTop.mp
    ((firstBulkRate_tendsto_zero B.MP.Cd B.MP.cd B.MP.cd_pos).eventually (gt_mem_nhds hTarget))
  refine ⟨max βOrd βSmall, ?_⟩
  intro β hlarge hβArity hβ ξ hξ w hw j Q D s U u marked
  obtain ⟨hFinite, hNorm⟩ :=
    hOrd β hlarge ((le_max_left βOrd βSmall).trans hβArity) hβ ξ hξ w hw j
  have hScale : D.shell.dStar.val ≤ C.reserve.dmax.val :=
    (C.point β hlarge hβ ξ hξ w hw).2.2.2.2.2.1.1
  have hGrowth := hmsosSampledShell_fixedMarkGrowth_le_dyadicWeight D.shell
    C.reserve.growth.property.le C.reserve.growth_le j
  have hMarked : s * marked ≤ (C.reserve.dmax.val * C.reserve.B.val) * dyadicWeight (3 / 4) j := by
    calc
      _ = (s * C.reserve.growth.val ^ j) * C.reserve.B.val := by dsimp only [marked]; ring
      _ ≤ (D.shell.dStar.val * dyadicWeight (3 / 4) j) * C.reserve.B.val :=
        mul_le_mul_of_nonneg_right hGrowth C.reserve.B.property.le
      _ ≤ _ := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale C.reserve.B.property.le)
          (Real.exp_nonneg _)
  have hOrdinary : integral * u ≤ 1 / 4 := by
    have hδ := (lt_div_iff₀ (show 0 < 4 * (integral * Kord) by positivity)).mp
      (hSmall β ((le_max_right βOrd βSmall).trans hβArity))
    have hδ' : integral * (Kord * coefficientRgMovingScale B.MP.Cd B.MP.cd β) ≤ 1 / 4 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
      let δ := coefficientRgMovingScale B.MP.Cd B.MP.cd β
      change integral * (Kord * δ) * 4 ≤ 1
      rw [show integral * (Kord * δ) * 4 = δ * (4 * (integral * Kord)) by ring]
      exact hδ.le
    exact (mul_le_mul_of_nonneg_left hNorm hInt.le).trans hδ'
  refine ⟨hFinite, hMarked, ?_⟩
  intro factor hFactor hImage point θ
  let p := C.widePoint.val / cGram
  let capacity := C.reserve.dmax.val * C.reserve.B.val
  have hp : 0 ≤ p := div_nonneg C.widePoint.property.le hGram.le
  have hCapacity : 0 ≤ capacity := mul_nonneg C.reserve.dmax.property.le C.reserve.B.property.le
  have hPhysical : p * capacity ≤ 1 / 160 := by
    have hRatio : p ≤ C.widePoint.val / C.wideCalc.cΓ :=
      div_le_div_of_nonneg_left C.widePoint.property.le C.wideCalc.cΓ_pos (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right hRatio hCapacity).trans (by
      rw [← mul_assoc]
      exact C.wideMarkedCap)
  have hPoint : integral * (θ * marked) ≤ 1 / 80 := by
    calc
      _ = (s * marked) * (p * factor) := by
        dsimp only [θ, point, p]
        field_simp [hInt.ne']
      _ ≤ (capacity * dyadicWeight (3 / 4) j) * (p * factor) :=
        mul_le_mul_of_nonneg_right hMarked (mul_nonneg hp hFactor)
      _ = (p * capacity) * (dyadicWeight (3 / 4) j * factor) := by ring
      _ ≤ (1 / 160 : ℝ) * 2 := mul_le_mul hPhysical hImage
        (mul_nonneg (Real.exp_nonneg _) hFactor) (by norm_num)
      _ = _ := by norm_num
  rw [mul_add]
  linarith only [hOrdinary, hPoint]

end TiltedIsing.Impl.Transfer

end
