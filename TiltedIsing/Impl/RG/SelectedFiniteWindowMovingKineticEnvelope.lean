-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedKineticEnvelope
public import TiltedIsing.Impl.RG.FiniteWindowHistory
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedOrdinaryCutPrice
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Small absolute kinetic price through the ordinary shells of the joint stop -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The joint stop gives a dimensionless side of at least sixteen on
each preceding ordinary shell, in the units used by the retained cuts. -/
theorem finiteWindow_preStop_scaledSide_ge (w : Window) {j : ℕ} (hj : j < jointStop w) :
    16 ≤ ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius w.D / 2 * w.L) := by
  let T := packet7InitialRadius w.D / 2 * w.L
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) w.pos
  have hSize : packet9TorusSize w.D w.L 0 = T := by
    unfold packet9TorusSize T packet7InitialRadius infraredScale
    simp only [pow_zero, div_one]
    ring
  have hlog : j + 1 ≤ Nat.log2 ⌊T / 8⌋₊ := by
    simpa only [jointStop, hSize] using Nat.succ_le_of_lt hj
  have hn : ⌊T / 8⌋₊ ≠ 0 := by
    intro hz
    rw [hz] at hlog
    simp at hlog
  have hp : (2 : ℝ)^(j+1) ≤ T / 8 :=
    (by exact_mod_cast (Nat.le_log2 hn).mp hlog :
      (2 : ℝ)^(j+1) ≤ (⌊T / 8⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  rw [pow_succ] at hp
  change 16 ≤ ((2 : ℝ)^j)⁻¹ * T
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  linarith

/-- The same small cut-price formula applies on each ordinary shell
before the joint stop, with constants fixed on the selected member
before choosing the chart or depth. The envelope can depend on the
incoming word prices, and covers every admissible table at that price. -/
theorem finiteWindowGroupedKineticEnvelope_of_preStop_wordPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B Γ κ₀ : ℝ, ∃ C : ℝ≥0∞, 0 < B ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ C < ⊤ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (κ a A : ℝ)
      (M : PlaneInputIndex → ℝ≥0∞),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let x := ∑' q, envelopeActivity A 1 j M q
      let K := (32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) + 96) *
        ENNReal.ofReal ((a^2)⁻¹)
      0 < κ → κ ≤ κ₀ → 0 < a → 0 < A → a ≤ A/2 → Γ ≤ (A/2)^2 →
      a + 4*Real.sqrt Γ ≤ A → (∀ q, M q < ⊤) →
      ENNReal.ofReal (2*(B/Γ)) * (2*x) ≤ (2 : ℝ≥0∞)⁻¹ →
      K * ((1+C)*x) ≤ ENNReal.ofReal (1/201) →
      ∃ E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞,
        (∑' p, E p) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc / 201) ∧
        ∀ (L : ℝ) (hL : 0 < L) (N : ℕ) (z : ℂ) (U : SelectedPlaneWords),
          let w : Window := ⟨D,L,hL,N⟩
          let T := packet7InitialRadius D/2*L
          letI : Fact (0 < R*T) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
            (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
          j < jointStop w → ‖z‖ ≤ 1/2 →
          (∀ q : PlaneInputIndex, Even q.1 → 0 < q.1 → q.2.1 = 0 →
            torusReceivingWordMass T κ j U q ≤ M q) →
          ∀ p, ‖finiteWindowGroupedKineticTerm w z j U p‖ₑ ≤ E p := by
  obtain ⟨B, Γ, κ₀, hB, hΓ, hκ₀, hPrice⟩ := finiteWindowGroupedKineticTerm_enorm_le_of_wordPrice P
  obtain ⟨C, hC, hSmallPrice⟩ := finiteWindowGroupedOrdinaryCutPrice_kineticGuard_le
  refine ⟨B, Γ, κ₀, C, hB, hΓ, hκ₀, hC, ?_⟩
  intro i j κ a A M D R x K hκ hCap ha hA haA hGram hConnected hM hSmall hActivity
  let Δ := (packet7C3Parameters D).sqrtDisc
  let E (p : Σ r, FiniteWindowGroupedCutIndex r) :=
    (ENNReal.ofReal Δ * K) *
      finiteWindowGroupedRetainedPrice j a B Γ M Fin.elim0 Fin.elim0 p.2.1 p.2.2
  refine ⟨E, hSmallPrice j a A B Γ Δ ha.le hA hB.le hΓ
    (packet7C3Parameters D).sqrtDisc_pos.le haA hGram hConnected M K hSmall hActivity, ?_⟩
  intro L hL N z U w T hj hz hWord p
  have hp : 0 < (2 : ℝ)^j := by positivity
  have hR : 0 < R := inv_pos.mpr hp
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos D) hL
  have hSide : 16 ≤ R * T := finiteWindow_preStop_scaledSide_ge w hj
  have hFine : Real.pi / T ≤ R/2/2 := by
    apply (div_le_iff₀ hT).mpr
    linarith [Real.pi_lt_four]
  have hRadius : packet7InitialRadius D/2 ≤ 1 := by
    unfold packet7InitialRadius
    have hΔ : Δ = Real.sqrt (referenceLatticeOrientedMatrix D).det := by
      unfold Δ GMT20Parameters.sqrtDisc
      rw [packet7C3_discriminant_eq]
    rw [← hΔ]
    rw [show 2 * D.shell.dStar.val / Δ / 2 = D.shell.dStar.val / Δ by ring]
    exact (div_le_one (packet7C3Parameters D).sqrtDisc_pos).mpr (dStar_le_packet7C3_sqrtDisc D)
  have hScale : 1 ≤ R*L :=
    (show (1 : ℝ) ≤ 16 by norm_num).trans
      (hSide.trans (mul_le_mul_of_nonneg_left (by
        unfold T
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hRadius hL.le) hR.le))
  have hSize : (2 * Real.pi / packet7InitialRadius D) * 2^j ≤ L := by
    have hSide' : 16 ≤ T / (2 : ℝ)^j := by
      simpa only [R, div_eq_inv_mul] using hSide
    have hDyadic := (le_div_iff₀ hp).mp hSide'
    have hPi := mul_le_mul_of_nonneg_right
      (show Real.pi ≤ 16 by linarith [Real.pi_lt_four]) hp.le
    rw [div_mul_eq_mul_div, div_le_iff₀ (packet7InitialRadius_pos D)]
    dsimp only [T] at hDyadic
    nlinarith only [hDyadic, hPi]
  have hMode (n) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      ∃ h : n ∈ irModes (packet7InitialRadius D) L,
        irEquiv (packet7InitialRadius D) L (⟨n,h⟩,(1 : ℤˣ)) ∈
          lowShellModes (packet7InitialRadius D) L j := by
    obtain ⟨hn', h⟩ := minimalModes_mem_lowShellModes_of_dyadic_size _
      (packet7InitialRadius_pos D) hL j hSize n (by simpa only [Finset.insert_comm] using hn)
    exact ⟨hn', h 1⟩
  have hBound := hPrice i z κ a j L hL N hκ hCap hz hScale ha hFine hMode U M p (by
    intro k
    have hm : finiteWindowAllocationDegree (Fin.elim0 : Fin 0 → Fin (p.1+1)) k = 0 :=
      Fintype.card_eq_zero
    exact ⟨hWord _ (p.2.1 k).1.property.1 (p.2.1 k).1.property.2 hm, hM _⟩)
  exact hBound.trans_eq (by dsimp only [E, Δ, K]; ac_rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
