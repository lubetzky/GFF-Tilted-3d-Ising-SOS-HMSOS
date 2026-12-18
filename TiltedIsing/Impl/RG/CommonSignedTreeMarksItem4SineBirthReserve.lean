-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PlainBirthSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineBirthProfile
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSinePencilReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveRootEnvelope

/-! # Degree and displacement reserves for the sine covariance birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- Sum the sine marked input profile against the geometric degree reserve.
There are three finite local profiles and one inherited profile on each
ordinary trimmed child. -/
theorem item4_sineBirthDegreeProfile_sum_of_wide {I : Type} (b B L : ℝ)
    (hb : 0 < b) (hbB : b < B) (hL : 0 ≤ L) (m : I → ℝ) (hm : Summable m) (hm₀ : ∀ i, 0 ≤ m i) :
    let e (i : I) (n : ℕ) := (b / B) ^ (n + 2) * m i
    let G := ∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * (b / B) ^ (n + 2)
    let C := (16 * 6 * Fintype.card JetLeg ^ 4 * 25 : ℝ) * L
    (∀ i n, 0 ≤ e i n) ∧
    (∀ i, Summable (fun n => (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * e i n)) ∧
    (∑' i, ENNReal.ofReal (∑' n, item4SineBirthDegreeProfile L e i n)) =
      ENNReal.ofReal (3 * C + G * ∑' i, m i) := by
  intro e G C
  have hB := hb.trans hbB
  have hq := div_pos hb hB
  have hq₁ := (div_lt_one hB).mpr hbB
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hG : 0 ≤ G := tsum_nonneg (fun n => by positivity)
  refine ⟨fun i n => mul_nonneg (pow_nonneg hq.le _) (hm₀ i), ?_, ?_⟩
  · intro i
    simpa only [e, mul_comm (m i)] using
      item4_polynomial_geometric_summable (Fintype.card JetLeg + 2) (m i) (hm₀ i) hq hq₁
  let F : Unit ⊕ Unit ⊕ Unit ⊕ I → ℝ :=
    Sum.elim (fun _ => C) (Sum.elim (fun _ => C) (Sum.elim (fun _ => C) (fun i => G * m i)))
  have hF₀ i : 0 ≤ F i := by
    rcases i with i | i | i | i
    · exact hC
    · exact hC
    · exact hC
    · exact mul_nonneg hG (hm₀ i)
  have hF i : (∑' n, item4SineBirthDegreeProfile L e i n) = F i := by
    rcases i with i | i | i | i
    · simpa only [item4SineBirthDegreeProfile, F, Sum.elim_inl, eq_comm] using
        (tsum_ite_eq (2 : ℕ) (fun _ => C))
    · simpa only [item4SineBirthDegreeProfile, F, Sum.elim_inr, Sum.elim_inl, eq_comm] using
        (tsum_ite_eq (0 : ℕ) (fun _ => C))
    · simpa only [item4SineBirthDegreeProfile, F, Sum.elim_inr, Sum.elim_inl, eq_comm] using
        (tsum_ite_eq (0 : ℕ) (fun _ => C))
    · simp only [item4SineBirthDegreeProfile, e, ← mul_assoc, tsum_mul_right, F, Sum.elim_inr, G]
  simp_rw [hF]
  obtain ⟨hS, hSum⟩ := item4_positiveCarry_sum m hm C G
  rw [← ENNReal.ofReal_tsum_of_nonneg hF₀ hS, hSum]

/-- The moving ordinary sine pairing and the unscaled direction share
a positive displacement radius. An addresswise scalar factor can be
taken outside the signed row when applying the resulting bounds. -/
theorem Item4Pencil.item4_sineBirthControls_of_scaledBall
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (k : ℕ) (hk : k < J) (κ c₁ cΓ M r : ℝ) (hM : 1 ≤ M) (hr : r ≤ 1)
    (hη : 0 < P.relativeActivity (k + 1)) :
    let E := Item4EndpointCoordinates D.p Q J
    let s := infraredScale D.shell (k + 1)
    let η := P.relativeActivity (k + 1)
    let G := P.basePair (k + 1)
    let dG := P.covarianceDirection (k + 1)
    let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
    let gOld (y : E) := G.perturb dG ((a y).1.covariance (k + 1))
    SineBranchShellControl G κ s c₁ cΓ M →
    SineBranchShellControl dG κ s (η * c₁) (η * cΓ) M →
    ∃ R : ℝ, 0 < R ∧
      (∃ T : SineBranchShellControl dG κ s (η * c₁) (η * cΓ) M, T.radius = R) ∧
      ∀ y ∈ ball (0 : E) r, ∃ S : SineBranchShellControl (gOld y) κ s (2 * c₁) (2 * cΓ) M,
        S.radius = R := by
  intro E s η G dG a gOld S T
  obtain ⟨S', T', he, hR⟩ := S.exists_sharedRadius T hM
  refine ⟨S'.radius, hR, ⟨T', he.symm⟩, ?_⟩
  intro y hy
  have hball : ‖y‖ < r := mem_ball_zero_iff.mp hy
  have hcoord : ‖y.2.1 ⟨k + 1, by omega⟩‖ ≤ 1 :=
    (norm_le_pi_norm _ _).trans ((norm_fst_le y.2).trans ((norm_snd_le y).trans (hball.le.trans hr)))
  have hθ : ‖(a y).1.covariance (k + 1)‖ ≤ η⁻¹ := by
    change ‖(if h : k + 1 < J + 1 then y.2.1 ⟨k + 1, h⟩ / (η : ℂ) else 0)‖ ≤ η⁻¹
    rw [dif_pos (show k + 1 < J + 1 by omega), norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le]
    exact (div_le_div_of_nonneg_right hcoord hη.le).trans_eq (one_div _)
  let A := S'.perturbWithSharedRadius T' he hη ((a y).1.covariance (k + 1)) hθ
  exact ⟨A.val, A.property⟩

end TiltedIsing.Impl.RG.Packet3
