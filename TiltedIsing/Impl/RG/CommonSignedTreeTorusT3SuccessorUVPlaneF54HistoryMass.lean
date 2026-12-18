-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSameShellF54
import TiltedIsing.Impl.RG.JetKernelTaylorJetAddition
import Mathlib.Tactic

/-! # Absolute local and sampled tests summed before collecting plane histories -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal

local notation "Pt" => ℤ × ℤ

/-- The local part of the zero-jet plane quadratic test at the
original outgoing separation. -/
@[expose] noncomputable def uvPlaneF54Local {R : ℝ} {α : Fin 2 → Fin 4}
    (φ : (i : Fin 2) → JetLowFunction R (α i)) (r : ℂ) (z : Pt) : ℂ :=
  (φ 0).value r *
    ((φ 1).value r + ((φ 1).directional (⟨(z.1 : ℝ), (z.2 : ℝ)⟩ : ℂ)).value r)

/-- One original sample of the zero-jet plane quadratic test. -/
@[expose] noncomputable def uvPlaneF54Sample
    (A : AdaptedInfraredCutoffData) (k : ℕ) {R : ℝ} {α : Fin 2 → Fin 4}
    (φ : (i : Fin 2) → JetLowFunction R (α i)) (r : ℂ) (z : Pt)
    (m : JetMultiIndex) (y : Pt) : ℂ :=
  let b : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
  let hb : (∑ i, (b i).order) < 2 := by simp [b, JetMultiIndex.zero, JetMultiIndex.order]
  if hm : m.order = 2 then
    let hm' : m.order = 2 - ∑ i, (b i).order := by
      simpa [b, JetMultiIndex.zero, JetMultiIndex.order] using hm
    let word := jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm')
    jetTaylorMonomial z m * (m.order.factorial : ℂ) *
      @jetTaylorSampling (jetF54SamplingKernel A) A.shell k m.order z y *
        jetTranslatedJetProduct φ word r ![0,y]
  else 0

/-- The absolute local term and the sum of individual sample norms for
one tested plane amplitude. The mask can select either sample window. -/
@[expose] noncomputable def uvPlaneF54TestMass
    (A : AdaptedInfraredCutoffData) (k : ℕ) (κ : ℝ) {R : ℝ} {α : Fin 2 → Fin 4}
    (φ : (i : Fin 2) → JetLowFunction R (α i)) (r : ℂ) (z : Pt) (amp : ℂ)
    (keep : JetMultiIndex → Pt → Bool) : ℝ≥0∞ :=
  let s := infraredScale A.shell k
  ENNReal.ofReal (jetPositionWeight κ s ![0,z]) * ‖amp * uvPlaneF54Local φ r z‖ₑ +
    ∑ m : JetMultiIndex, ∑' y : Pt, if keep m y then
      ENNReal.ofReal (jetPositionWeight κ s ![0,y]) * ‖amp * uvPlaneF54Sample A k φ r z m y‖ₑ else 0

private theorem uvPlaneF54_pairJet_norm_le
    {R s M : ℝ} {α : Fin 2 → Fin 4} (φ : (i : Fin 2) → JetLowFunction R (α i))
    (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hjet : ∀ i m x, ‖((φ i).jet m).value x‖ ≤ M * s ^ m.order)
    (word : Fin 2 → JetMultiIndex) (r : ℂ) (y : Pt) :
    ‖jetTranslatedJetProduct φ word r ![0,y]‖ ≤ M^2 * s ^ ((word 0).order + (word 1).order) := by
  rw [jetTranslatedJetProduct, Fin.prod_univ_two, norm_mul, pow_add, pow_two]
  exact (mul_le_mul (hjet 0 (word 0) _) (hjet 1 (word 1) _) (norm_nonneg _)
    (mul_nonneg hM (pow_nonneg hs _))).trans_eq (by ring)

/-- Sum the literal same-shell plane test on individual histories.
The amplitude still contains the original primitive, Wick and exterior
factors and can contain both ordered pairings. Each history has its own
sample mask. The common bound applies to a retained mask or its complement. -/
theorem physicalT3_planeF54_sameShell_historyMass_le_of_scaledJets :
    ∃ κCap : ℝ, 0 < κCap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κCap →
      ∃ C : ℝ, 0 < C ∧ ∀ (A : AdaptedInfraredCutoffData) (k : ℕ)
        {H : Type*} (amp : H → ℂ) (sep : H → Pt) (keep : H → JetMultiIndex → Pt → Bool)
        {R M : ℝ} (hM : 0 ≤ M) {α : Fin 2 → Fin 4}
        (φ : (i : Fin 2) → JetLowFunction R (α i)) (r : ℂ),
        let s := infraredScale A.shell k
        (∀ i m x, ‖((φ i).jet m).value x‖ ≤ M * s ^ m.order) →
        (∑' h : H, uvPlaneF54TestMass A k κ φ r (sep h) (amp h) (keep h)) ≤
          ENNReal.ofReal (C * M^2) * ∑' h : H,
            ENNReal.ofReal (jetPositionWeight (κ * Real.sqrt 2) s ![0,sep h]) * ‖amp h‖ₑ := by
  obtain ⟨κCap, hκCap, hsample⟩ := physicalT3_planeF54_sameShell_testedSampleMass_le_of_scaledJets
  refine ⟨κCap, hκCap, fun κ hκ hκcap => ?_⟩
  obtain ⟨Cs, hCs, hS⟩ := hsample κ hκ hκcap
  obtain ⟨Cl, hCl, hL⟩ := physicalT3_planeF54_sameShell_localMass_le_of_scaledJets κ hκ
  let N := ∑ m : JetMultiIndex, (m.order.factorial : ℝ)
  refine ⟨Cl + Cs*N, by positivity, ?_⟩
  intro A k H amp sep keep R M hM α φ r s hjet
  have hs : 0 < s := div_pos A.shell.dStar.property (by positivity)
  have hzero : JetMultiIndex.zero.order = 0 := rfl
  have hvalue (i : Fin 2) : ‖(φ i).value r‖ ≤ M := by
    simpa only [JetLowFunction.jet_zero, hzero, pow_zero, mul_one] using
      hjet i JetMultiIndex.zero r
  have hunit (i : Fin 2) :
      ‖((φ 1).directional (if i = 0 then 1 else Complex.I)).value r‖ ≤ M*s := by
    have hi : (JetMultiIndex.unit i).order = 1 := by
      fin_cases i <;> norm_num [JetMultiIndex.order, JetMultiIndex.unit, Fin.sum_univ_two]
    simpa only [JetLowFunction.jet_unit, hi, pow_one] using hjet 1 (JetMultiIndex.unit i) r
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro h
  change ENNReal.ofReal (jetPositionWeight κ s ![0,sep h]) *
      ‖amp h * uvPlaneF54Local φ r (sep h)‖ₑ +
      (∑ m : JetMultiIndex, ∑' y : Pt, if keep h m y then
        ENNReal.ofReal (jetPositionWeight κ s ![0,y]) *
          ‖amp h * uvPlaneF54Sample A k φ r (sep h) m y‖ₑ else 0) ≤ _
  let w := jetPositionWeight (κ * Real.sqrt 2) s ![0,sep h]
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hloc :
      ENNReal.ofReal (jetPositionWeight κ s ![0,sep h]) * ‖amp h * uvPlaneF54Local φ r (sep h)‖ₑ ≤
        ENNReal.ofReal (Cl * M^2 * w) * ‖amp h‖ₑ := by
    have hbound := hL hs φ r (sep h) hM hvalue
      (by simpa using hunit 0) (by simpa using hunit 1)
    let w₀ := jetPositionWeight κ s ![0,sep h]
    have hw₀ : 0 ≤ w₀ := Real.exp_nonneg _
    have he : ENNReal.ofReal w₀ * ‖amp h * uvPlaneF54Local φ r (sep h)‖ₑ =
        ENNReal.ofReal (w₀ * ‖uvPlaneF54Local φ r (sep h)‖) * ‖amp h‖ₑ := by
      rw [enorm_mul, ENNReal.ofReal_mul hw₀, ofReal_norm]
      ring
    change ENNReal.ofReal w₀ * _ ≤ _
    rw [he]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hbound) le_rfl
  have hsamples (m : JetMultiIndex) :
      (∑' y : Pt, if keep h m y then ENNReal.ofReal (jetPositionWeight κ s ![0,y]) *
        ‖amp h * uvPlaneF54Sample A k φ r (sep h) m y‖ₑ else 0) ≤
        ENNReal.ofReal (M^2 * (Cs * (m.order.factorial : ℝ) * w)) * ‖amp h‖ₑ := by
    by_cases hm : m.order = 2
    · let b : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
      let hb : (∑ i, (b i).order) < 2 := by simp [b, JetMultiIndex.zero, JetMultiIndex.order]
      let hm' : m.order = 2 - ∑ i, (b i).order := by
        simpa [b, JetMultiIndex.zero, JetMultiIndex.order] using hm
      let word := jetQuadraticOutputWord b m (jetQuadraticTaylor_add_order_le b m hb hm')
      have horder : (word 0).order + (word 1).order = m.order := by
        change (b 0).order + ((b 1).add_of_order_le m
          (jetQuadraticTaylor_add_order_le b m hb hm')).order = m.order
        rw [JetMultiIndex.add_of_order_le_order]
        change 0 + (0 + m.order) = m.order
        simp only [zero_add]
      have hj (y : Pt) : ‖jetTranslatedJetProduct φ word r ![0,y]‖ ≤ M^2 * s^m.order := by
        rw [← horder]
        exact uvPlaneF54_pairJet_norm_le φ hs.le hM hjet word r y
      simpa only [uvPlaneF54Sample, dite_eq_left hm] using hS A k φ (sep h) r m hm
        (amp h) (fun y => keep h m y = true) (sq_nonneg M) hj
    · simp only [uvPlaneF54Sample, dite_eq_right hm, mul_zero, enorm_zero, ite_self, tsum_zero, zero_le]
  refine (add_le_add hloc (Finset.sum_le_sum fun m _ => hsamples m)).trans_eq ?_
  rw [← Finset.sum_mul, ← add_mul, ← ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => by positivity), ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  change Cl * M^2 * w + (∑ m : JetMultiIndex, M^2 * (Cs * (m.order.factorial : ℝ) * w)) =
    (Cl + Cs*N) * M^2 * w
  rw [add_mul, add_mul]
  congr 1
  simp only [N, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m _
  ring

end TiltedIsing.Impl.RG.Packet3
