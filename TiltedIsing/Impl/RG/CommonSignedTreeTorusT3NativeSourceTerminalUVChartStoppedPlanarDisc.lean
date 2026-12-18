-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartEvaluatedDiscGrowth
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge
open scoped ENNReal

/-- Choose a support-dependent closed disc uniformly over the members
with the indicated initial scale bounds. The arbitrary positive mass
cap is fixed before the support and before the trajectory. -/
theorem runningSource_widePlanarMass_on_smallDisc_of_wordBudgets
    {κ ρ Slo Shi R B M : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hlo : 0 < Slo)
    (hR : 0 < R) (hB : 0 ≤ B) (hM : 0 < M)
    (E : Finset CoefficientRgEdge) {rad : NNReal} (hrad : 0 < rad) :
    let sites := fun i : Fin (Fintype.card E) =>
      selectedPatchFourierCoord ((Fintype.equivFin E).symm i).val.1
    ∃ r : ℝ, 0 < r ∧ r ≤ (rad : ℝ) / 2 ∧
      ∀ {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
      {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
      (T : Packet8NativeTrajectoryAt hb hx w d),
      let s := infraredScale T.native.shell
      Slo ≤ s 0 → T.native.shell.dStar.val ≤ Shi →
      ∀ (j : ℕ),
      (∀ k (e : Fin (k + 1) → E),
        Summable (T.runningSourceWordRow j κ ρ (Subtype.val ∘ e)) ∧
          (∑' z, T.runningSourceWordRow j κ ρ (Subtype.val ∘ e) z) * R ^ (k + 1) ≤
            (7 / 6 : ℝ) ^ j * B) →
      (∀ (n : ℕ) (a : Fin n → JetLeg) (z : Fin n → ℤ × ℤ),
        ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
          (fun X : CoefficientRgFiniteSource E => sourceRGSourceFieldDifference T.native
            T.shells T.prescription T.compensated T.sourceField j X n a z) p 0 rad) →
      ∀ (X : CoefficientRgFiniteSource E), ‖X‖ ≤ r →
      planarSourcedJetRowNorm sites (fun n => sourceRGSourceFieldDifference T.native T.shells
        T.prescription T.compensated T.sourceField j X (n + 2)) 2 κ ρ (s j) ≤
        ENNReal.ofReal ((7 / 3 : ℝ) ^ j * M) := by
  intro sites
  let η := min 1 (M * Slo / (B + 1))
  let C := Real.exp (κ * Real.sqrt (Shi * planarTupleDiameter sites))
  let L := (E.card : ℝ) + 1
  let a := R * η / (2 * (L * C))
  let r := min ((rad : ℝ) / 2) a
  have hη : 0 < η := lt_min zero_lt_one (by positivity)
  have hC : 0 < C := Real.exp_pos _
  have hL : 0 < L := by dsimp only [L]; positivity
  have ha : 0 < a := by dsimp only [a]; positivity
  have hr : 0 < r := lt_min (half_pos (by exact_mod_cast hrad)) ha
  have hrr : r ≤ (rad : ℝ) / 2 := min_le_left _ _
  refine ⟨r, hr, hrr, ?_⟩
  intro F β x y hb hx w d T s hSlo hShi j hWord hSeries X hX
  have hPack : (E.card : ℝ) * r / R * C ≤ η / 2 := by
    have hCard : (E.card : ℝ) ≤ L := le_add_of_nonneg_right zero_le_one
    calc
      _ ≤ L * a / R * C :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul hCard (min_le_right _ _) hr.le hL.le) hR.le) hC.le
      _ = η / 2 := by dsimp only [a]; field_simp
  have hRad : X ∈ Metric.eball 0 (rad : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal, Metric.mem_eball, edist_lt_ofReal, dist_zero_right]
    exact hX.trans_lt (hrr.trans_lt (half_lt_self (by exact_mod_cast hrad)))
  have hSites (e : E) : selectedPatchFourierCoord e.val.1 ∈ Set.range sites :=
    ⟨Fintype.equivFin E e, by simp [sites]⟩
  obtain ⟨hFin, hNorm⟩ := T.runningSource_evaluatedPinnedMass_le_growth_of_packedDisc j κ ρ hκ hρ
    X sites hSites hη (min_le_left _ _) hr.le hR hB hShi hX hPack hWord hRad hSeries
  have hCap : η * (B / s 0) ≤ M := by
    have hs : 0 < s 0 := hlo.trans_le hSlo
    have hηB := (le_div_iff₀ (by positivity : 0 < B + 1)).mp
      (min_le_right (1 : ℝ) (M * Slo / (B + 1)))
    rw [← mul_div_assoc, div_le_iff₀ hs]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans
      (hηB.trans (mul_le_mul_of_nonneg_left hSlo hM.le))
  rw [← ENNReal.ofReal_toReal hFin.ne]
  exact ENNReal.ofReal_le_ofReal (hNorm.trans (mul_le_mul_of_nonneg_left hCap (by positivity)))

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
