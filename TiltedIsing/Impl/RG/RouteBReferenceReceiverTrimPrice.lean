-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # Price of the Taylor branches on the Route B receiver's own shell -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem receiverShellWeight_le {I : Type*} [Fintype I] [Nonempty I]
    (κ r : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    referencePlanar_steinerWeight κ (r • x) ≤
      4 * referencePlanar_steinerWeight (Real.sqrt 2 * κ) ((r/2) • x) := by
  classical
  let e := (LinearEquiv.smulOfNeZero ℝ (ℝ × ℝ) (2 : ℝ) (by norm_num)).toEquiv
  have he (x y : ℝ × ℝ) : dist (e x) (e y) ≤ 2 * dist x y := by
    change dist ((2 : ℝ) • x) ((2 : ℝ) • y) ≤ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num), dist_eq_norm]
  let F := Finset.univ.image ((r/2) • x)
  have hF : F.Nonempty := Finset.univ_nonempty.image _
  have heF : F.map e.toEmbedding = Finset.univ.image (r • x) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
    funext k
    change (2 : ℝ) • ((r/2) • x k) = r • x k
    rw [smul_smul, show 2 * (r/2) = r by ring]
  have h := referenceUV_steinerWeight_map_le e 2 (by norm_num) he κ hκ F hF
  rw [heF] at h
  unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
  exact ENNReal.ofReal_le_ofReal (by norm_num at h ⊢; exact h)

private theorem receiverLabelMass_le_at_half_radius {f m : ℕ}
    (κ a r : ℝ) (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hr : 0 < r) (hf : 0 < f) (hm : m ≤ 2)
    (dirs : Fin f → List (Fin 2)) (hDirs : ∀ k, (dirs k).length ≤ 2) (U : VM f m) :
    nativePositionPlaneLabelMass κ a r dirs U ≤
      4 * nativePositionPlaneLabelMass (Real.sqrt 2 * κ) (8*a) (r/2) dirs U := by
  let R := r/2
  have hR : 0 < R := half_pos hr
  let K := ordinaryJetOrder dirs
  have hK : K ≤ 2*f := by
    calc
      K ≤ ∑ _ : Fin f, 2 := Finset.sum_le_sum fun k _ => hDirs k
      _ = 2*f := by simp [mul_comm]
  have hPow : (2 : ℝ)^(K+m) ≤ 4 * 4^f := by
    refine (pow_le_pow_right₀ (by norm_num) (show K+m ≤ 2*f+2 by omega)).trans_eq ?_
    rw [pow_add, pow_mul]
    ring
  have hRoot : Real.sqrt r ≤ 2 * Real.sqrt R := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hr.le, Real.sq_sqrt hR.le]
    dsimp [R]
    linarith
  have hCoeff : a^f * (Real.sqrt r)^f * r^(K+m) / r^2 ≤
      (8*a)^f * (Real.sqrt R)^f * R^(K+m) / R^2 := by
    calc
      _ ≤ a^f * (2 * Real.sqrt R)^f * r^(K+m) / r^2 := by gcongr
      _ = (2*a)^f * (Real.sqrt R)^f * R^(K+m) / R^2 * ((2:ℝ)^(K+m) / 4) := by
        rw [show r = 2*R by dsimp [R]; ring, mul_pow 2 R (K+m), mul_pow 2 R 2]
        simp only [mul_pow]
        ring
      _ ≤ (2*a)^f * (Real.sqrt R)^f * R^(K+m) / R^2 * 4^f :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ (by norm_num)).mpr (by linarith)) (by positivity)
      _ = _ := by
        rw [mul_pow 8 a, mul_pow 2 a, show (8 : ℝ) = 2 * 4 by norm_num, mul_pow 2 4]
        ring
  let : Nonempty (Slots f m) := ⟨.inl ⟨0, hf⟩⟩
  have hWeight := lintegral_mono (μ := U.variation) (receiverShellWeight_le κ r hκ)
  rw [lintegral_const_mul' _ _ (by norm_num)] at hWeight
  unfold nativePositionPlaneLabelMass
  calc
    _ ≤ ENNReal.ofReal ((8*a)^f * (Real.sqrt R)^f * R^(K+m) / R^2) *
        (4 * ∫⁻ x, referencePlanar_steinerWeight (Real.sqrt 2 * κ) ((r/2) • x) ∂U.variation) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hCoeff) hWeight
    _ = _ := mul_left_comm _ _ _

private theorem receiverTrimFamily_mass_le
    {I : Type*} {f m : ℕ} {dirs : I → Fin f → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim f m (dirs i)) (U : I → VM f m)
    (κ a R : ℝ) (he : Even f) (hf : 0 < f) (hm : m ≤ 2)
    (hκ : 0 < κ) (ha : 0 ≤ a) (hR : 0 < R)
    (hDirs : ∀ i (b : (trim i).Branch) k, ((trim i).directions b k).length ≤ 2) :
    let k := Real.sqrt 2 * κ
    (∑' l : NativePositionTrimFamilyLabel trim, nativePositionPlaneLabelMass κ a R
      ((trim l.1).directions l.2) ((trim l.1).measure nativePositionTrimGeometryP (U l.1) l.2)) ≤
      128 * ENNReal.ofReal (nativePositionPlaneTrimConstant k) *
      nativeJetPlaneFamilyMass (fun _ : I => f) k (8*a) R R dirs U := by
  intro k
  have hk : 0 < k := by dsimp [k]; positivity
  let row (l : NativePositionTrimFamilyLabel trim) : VM f m :=
    (trim l.1).measure nativePositionTrimGeometryP (U l.1) l.2
  let q (l : NativePositionTrimFamilyLabel trim) := (trim l.1).directions l.2
  let Mass := nativeJetPlaneFamilyMass (fun _ : I => f) k (8*a) R R dirs U
  have hTrim : nativeJetPlaneFamilyMass (fun _ : NativePositionTrimFamilyLabel trim => f)
      k (8*a) (R/2) (R/2) q row ≤
      32 * ENNReal.ofReal (nativePositionPlaneTrimConstant k) * Mass := by
    have h := nativePositionPlaneCarry_trimmedMass_le trim (fun _ => hf) (fun _ => he)
      k (8*a) R hk (by positivity) hR 1 1 (by norm_num) U
      (fun z => complexMeasure_isFiniteMeasure_variation (U z))
    have hRow : nativePositionTrimFamily trim nativePositionTrimGeometryP (1 : ℂ)
        (fun z => (1 : ℂ)^(f/2) • U z) = row := by
      funext l
      dsimp only [nativePositionTrimFamily, row]
      simp
    rw [hRow] at h
    exact h
  calc
    _ ≤ 4 * nativeJetPlaneFamilyMass (fun _ : NativePositionTrimFamilyLabel trim => f)
        k (8*a) (R/2) (R/2) q row := by
      unfold nativeJetPlaneFamilyMass
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum fun l =>
        receiverLabelMass_le_at_half_radius κ a R hκ.le ha hR hf hm
          (q l) (hDirs l.1 l.2) (row l)
    _ ≤ 4 * (32 * ENNReal.ofReal (nativePositionPlaneTrimConstant k) * Mass) :=
      mul_le_mul' le_rfl hTrim
    _ = _ := by rw [← mul_assoc, ← mul_assoc, show (4 : ℝ≥0∞) * 32 = 128 by norm_num]

/-- The Taylor branches of a prepared receiver slice are controlled at their
own shell by paying the larger field price and spatial exponent on input. -/
theorem routeB_receiverTrimBranchMass_le_of_prepared
    (D : AdaptedInfraredCutoffData) (g κ a : ℝ) (j f m : ℕ) (V : State)
    (he : Even f) (hf : 0 < f) (hm : m ≤ 2) (hκ : 0 < κ) (ha : 0 ≤ a) :
    let R := ((2 : ℝ)^j)⁻¹
    let k := Real.sqrt 2 * κ
    let U (z : ReceiverLegs f × (Fin m → Fin 3)) := prepared D g j (V j) f m z.1 z.2
    let trim (z : ReceiverLegs f × (Fin m → Fin 3)) := receiverTrim he hf hm z.1
    (∑' l : NativePositionTrimFamilyLabel trim, nativePositionPlaneLabelMass κ a R
      ((trim l.1).directions l.2) ((trim l.1).measure nativePositionTrimGeometryP (U l.1) l.2)) ≤
      128 * ENNReal.ofReal (nativePositionPlaneTrimConstant k) *
      nativeJetPlaneFamilyMass (fun _ : ReceiverLegs f × (Fin m → Fin 3) => f)
        k (8*a) R R (fun z => selectedPlaneDirections ∘ z.1) U := by
  intro R k U trim
  have hR : 0 < R := by dsimp [R]; positivity
  exact receiverTrimFamily_mass_le trim U κ a R he hf hm hκ ha hR (fun z b =>
    receiverCap (trim z) (fun t => selectedPlaneDirections_length_le_two (z.1 t)) b)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
