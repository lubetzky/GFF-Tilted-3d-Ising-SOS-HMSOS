-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondWickOrders
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopProbeMass
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic

/-! # The absolute ratio and branching quartic on prepared point words

The first spatial moment goes into the kinetic readout. The quartic
readout uses only the constant Fourier weight. All branching orders
carry two small support activities on the same interval.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native
open scoped ENNReal

/-- Fast point-word contraction on the first inner shell, with a
lower cutoff `s₀` for the insertion count minus one. -/
noncomputable def secondPointFast (K : PlaneKernel) (z : ℂ) (s₀ : ℕ) : PlaneKernel :=
  fun d w => ∑' s : ℕ, ((s + s₀ + 1).factorial : ℂ)⁻¹ *
    ∑' D : PlaneWickDatum (s + s₀ + 1) d, planeWickTerm (planeCovariance 1 z) K w D

private theorem enorm_weighted_pointFast_le (K : PlaneKernel) (z : ℂ)
    (s₀ d : ℕ) (w : RootedTopWord d) (c : ℂ)
    (hc : ∀ s (D : PlaneWickDatum (s + s₀ + 1) d),
      ‖c‖ ≤ planeTopSupportMoment (Finset.univ.biUnion (planeTopDatumSupport D w.val))) :
    ‖c * secondPointFast K z s₀ d w.val‖ₑ ≤
      ∑' s : ℕ, ∑' D : PlaneWickDatum (s + s₀ + 1) d, planeSecondWickMass K z (s + s₀) d (w, D) := by
  rw [secondPointFast, ← tsum_mul_left]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun s => ?_)
  simp_rw [← mul_assoc, ← tsum_mul_left]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun D => ?_)
  have hF : ‖((s + s₀ + 1).factorial : ℂ)⁻¹‖ₑ =
      ((s + s₀ + 1).factorial : ℝ≥0∞)⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_natCast, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast]
  simp only [planeSecondWickMass, Prod.fst, Prod.snd, enorm_mul, hF]
  calc
    _ = ((s + s₀ + 1).factorial : ℝ≥0∞)⁻¹ *
        ‖planeWickTerm (planeCovariance 1 z) K w.val D‖ₑ * ‖c‖ₑ := by ac_rfl
    _ ≤ _ := by
      simp only [← ofReal_norm]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hc s D))

private theorem secondPointFast_ratio_enorm_le (K : PlaneKernel) (z : ℂ) (s₀ : ℕ) :
    ‖planeRatio (secondPointFast K z s₀)‖ₑ ≤
      ∑' s : ℕ, ∑' i, planeSecondWickMass K z (s + s₀) 0 i := by
  let f (r : Position) : RootedTopWord 0 := ⟨planeTopKineticProbe r, rfl⟩
  have hinj : Function.Injective f :=
    fun r r' h => planeTopKineticProbe_injective (congrArg Subtype.val h)
  rw [planeRatio_eq_topProbe]
  calc
    _ ≤ ∑' r, ∑' s : ℕ, ∑' D : PlaneWickDatum (s + s₀ + 1) 0,
        planeSecondWickMass K z (s + s₀) 0 (f r, D) :=
      enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun r =>
        enorm_weighted_pointFast_le K z s₀ 0 (f r) (planeTopKineticWeight r)
          (fun s D => planeTopKineticWeight_norm_le_support r D))
    _ ≤ ∑' w : RootedTopWord 0, ∑' s : ℕ, ∑' D : PlaneWickDatum (s + s₀ + 1) 0,
        planeSecondWickMass K z (s + s₀) 0 (w, D) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj (fun w =>
        ∑' s, ∑' D : PlaneWickDatum (s + s₀ + 1) 0, planeSecondWickMass K z (s + s₀) 0 (w, D))
    _ = _ := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun s => ENNReal.tsum_prod'.symm

private theorem secondPointFast_ell_enorm_le (K : PlaneKernel) (z : ℂ) (s₀ : ℕ) :
    ‖planeEll (secondPointFast K z s₀)‖ₑ ≤
      ∑' s : ℕ, ∑' i, planeSecondWickMass K z (s + s₀) 1 i := by
  let g (i : PlaneTopQuarticProbe) : RootedTopWord 1 := ⟨planeTopQuarticProbe i, rfl⟩
  have hinj : Function.Injective g :=
    fun r r' h => planeTopQuarticProbe_injective (congrArg Subtype.val h)
  have he (x : Position × Position × Position) :
      planeQuarticTerm (secondPointFast K z s₀) x =
        ∑ σ : Equiv.Perm (Fin 4), planeTopQuarticWeight (x, σ) *
          secondPointFast K z s₀ 1 (planeTopQuarticProbe (x, σ)) := by
    apply Finset.sum_congr rfl
    intro σ _
    simp only [planeTopQuarticWeight, planeTopQuarticProbe]
    ring
  rw [planeEll]
  calc
    _ ≤ ∑' x, ∑ σ : Equiv.Perm (Fin 4),
        ‖planeTopQuarticWeight (x, σ) *
          secondPointFast K z s₀ 1 (planeTopQuarticProbe (x, σ))‖ₑ :=
      enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun x => by
        rw [he]; exact enorm_sum_le _ _)
    _ ≤ ∑' i : PlaneTopQuarticProbe, ∑' s : ℕ, ∑' D : PlaneWickDatum (s + s₀ + 1) 1,
        planeSecondWickMass K z (s + s₀) 1 (g i, D) := by
      rw [show (∑' i : PlaneTopQuarticProbe, ∑' s : ℕ, ∑' D : PlaneWickDatum (s + s₀ + 1) 1,
        planeSecondWickMass K z (s + s₀) 1 (g i, D)) =
        ∑' x : Position × Position × Position, ∑' σ : Equiv.Perm (Fin 4),
          ∑' s : ℕ, ∑' D : PlaneWickDatum (s + s₀ + 1) 1,
            planeSecondWickMass K z (s + s₀) 1 (g (x, σ), D) from ENNReal.tsum_prod']
      apply ENNReal.tsum_le_tsum
      intro x
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun σ _ =>
        enorm_weighted_pointFast_le K z s₀ 1 (g (x, σ)) (planeTopQuarticWeight (x, σ))
          (fun s D => planeTopQuarticWeight_norm_le_support (x, σ) D)
    _ ≤ ∑' w : RootedTopWord 1, ∑' s : ℕ, ∑' D : PlaneWickDatum (s + s₀ + 1) 1,
        planeSecondWickMass K z (s + s₀) 1 (w, D) :=
      ENNReal.tsum_comp_le_tsum_of_injective hinj (fun w =>
        ∑' s, ∑' D : PlaneWickDatum (s + s₀ + 1) 1, planeSecondWickMass K z (s + s₀) 1 (w, D))
    _ = _ := by
      rw [ENNReal.tsum_comm]
      exact tsum_congr fun s => ENNReal.tsum_prod'.symm

/-- The all-order dressed point-word kinetic output is at most eight
times its pinned incoming mass. The branching quartic is at most
`32 * G * δ²`, with `G` the positive row sum of the line envelope.
The unary quartic is separate and uses the high-degree input. -/
theorem secondPointFast_readouts_le_of_pinned :
    ∃ R G : ℝ, 1 ≤ R ∧ 0 ≤ G ∧ ∀ (K : PlaneKernel), PlaneAlternating K →
      ∀ (z : ℂ), ‖z‖ ≤ 1 / 2 → ∀ δ : ℝ, 0 ≤ δ → 4 * G * δ ≤ 1 / 2 →
      (∀ x : Leg, (∑' S : {S : Finset Leg // x ∈ S},
        planeMomentSupportActivity K R 1 S.val) ≤ ENNReal.ofReal δ) →
      ‖planeRatio (secondPointFast K z 0)‖ ≤ 8 * δ ∧
      ‖planeEll (secondPointFast K z 1)‖ ≤ 32 * G * δ ^ 2 := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeSecondWickMass_order_le
  let G := 8 * ∑' x, M x
  have hG : 0 ≤ G := mul_nonneg (by norm_num) (tsum_nonneg hM₀)
  refine ⟨R * Real.exp 1, G, one_le_mul_of_one_le_of_one_le hR (Real.one_le_exp zero_le_one),
    hG, fun K hK z hz δ hδ hsmall hP => ?_⟩
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hsmall' : 4 * (ENNReal.ofReal G * ENNReal.ofReal δ) ≤ 1 / 2 := by
    have hh : ENNReal.ofReal (1 / 2 : ℝ) = (1 : ℝ≥0∞) / 2 := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [← ENNReal.ofReal_mul hG, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num), ← mul_assoc, ← hh]
    exact ENNReal.ofReal_le_ofReal hsmall
  constructor
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hratio := secondPointFast_ratio_enorm_le K z 0
    simp only [Nat.add_zero] at hratio
    exact hratio.trans ((ENNReal.tsum_le_tsum fun s => H K hK z hz s 0 (by omega)).trans
      (planeMarkedSeries_le_of_pinned K R hR₀ 1 M hM hM₀ (ENNReal.ofReal δ) hP hsmall'))
  · apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul (by positivity : 0 ≤ 32 * G), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_pow hδ]
    exact (secondPointFast_ell_enorm_le K z 1).trans
      ((ENNReal.tsum_le_tsum fun s => H K hK z hz (s + 1) 1 le_rfl).trans
        (planeMarkedBranching_le_of_pinned K R hR₀ 1 M hM hM₀ (ENNReal.ofReal δ) hP hsmall'))

end TiltedIsing.Impl.Reference.GMT17Printed
