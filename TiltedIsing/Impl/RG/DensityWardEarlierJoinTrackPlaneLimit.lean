-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinMovingTrack
import TiltedIsing.Impl.RG.DensityWardEarlierJoinOutgoingWord
import all TiltedIsing.Impl.RG.ReferencePlanarBandCoefficient

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed two-source history converges along each occurrence label at
every shell. Its outgoing torus prices bound the corresponding plane words
at the next shell, where the same signed recursion continues. -/
theorem nativeEarlierJoinMovingTrack_tendsto_plane
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (start : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let Side := Ioi (0 : ℝ)
      let l : Filter Side := comap Subtype.val atTop
      let T (L : Side) := packet7InitialRadius D / 2 * L.val
      let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
      let hR (j : ℕ) : 0 < R j := inv_pos.mpr (pow_pos zero_lt_two j)
      let mass (j : ℕ) (L : Side) {f m : ℕ} (μ : VM f m) :=
        let : Fact (0 < R j*T L) := ⟨mul_pos (hR j)
          (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (R j*T L) κ (R j • x) ∂μ.variation
      let planeMass (j : ℕ) {f m : ℕ} (μ : VM f m) :=
        ∫⁻ x, referencePlanar_steinerWeight κ (R j • x) ∂μ.variation
      (∀ j, start ≤ j → ‖nativeStepRatio D g j‖ < 1/4) →
      ∀ {H : Type} (birth : H → NativeEarlierJoinWord 2)
        {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
        (A : Side → ∀ a, VM (birth a).degree 2) (O : Side → ∀ j k, VM (ordinary j k).degree 0),
      let V := nativeEarlierJoinPlaneTrack birth D g start ordinary
      let U (L : Side) :=
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        nativeEarlierJoinMovingTrack birth D g L.val start ordinary (A L) (O L)
      (∀ a, Tendsto (fun L => mass start L (A L a - (birth a).measure)) l (𝓝 0)) →
      (∀ a, planeMass start (birth a).measure < ⊤) →
      (∀ j k, planeMass j (ordinary j k).measure < ⊤) →
      (∀ j k, Tendsto (fun L => mass j L (O L j k - (ordinary j k).measure)) l (𝓝 0)) →
      (∀ j k, ∃ C < ⊤, ∀ᶠ L in l,
        mass j L (O L j k) ≤ C ∧ mass j L (ordinary j k).measure ≤ C) →
      ∀ (ρ : ℝ), 0 < ρ →
      (∀ n, ∃ B < ⊤, ∀ᶠ L in l,
        let : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
        let track := nativeEarlierJoinTrack (fun a => {birth a with measure := A L a}) D g L.val
          start (fun j k => {ordinary j k with measure := O L j k}) n
        nativeEarlierJoinFamilyMass track.2 (T L) κ ρ (R (start+n)) ≤ B) →
      ∀ n a, Tendsto (fun L => mass (start+n) L (U L n a - ((V n).2 a).measure)) l (𝓝 0) ∧
        planeMass (start+n) ((V n).2 a).measure < ⊤ := by
  obtain ⟨κ₀, hκ₀, hChild⟩ := earlierJoinChild_weightedVariation_tendsto_planeChild P
  refine ⟨κ₀, hκ₀, ?_⟩
  intro i g start κ hκ hCap D Side l T R hR mass planeMass hRatio H birth I ordinary A O V U
    hBirth hPlaneBirth hPlaneOrd hOrd hOrdPrice ρ hρ hFamilyPrice
  have hCofinal : map (Subtype.val : Side → ℝ) l = atTop := by
    apply map_comap_of_mem
    rw [Subtype.range_val_subtype]
    exact eventually_gt_atTop 0
  let : l.NeBot := Filter.NeBot.of_map (by rw [hCofinal]; infer_instance)
  let Tpos (L : Side) : Ioi (0 : ℝ) := ⟨T L, mul_pos (packet7InitialRadius_half_pos D) L.property⟩
  have hT : Tendsto (fun L => (Tpos L).val) l atTop :=
    (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).mpr
      (show Tendsto (Subtype.val : Side → ℝ) l atTop from hCofinal.le)
  have hPrice (n : ℕ) (a : (V n).1) : ∃ B < ⊤, ∀ᶠ L in l, mass (start+n) L (U L n a) ≤ B := by
    obtain ⟨B,hB,hFamily⟩ := hFamilyPrice n
    let j := start+n
    let word := (V n).2 a
    let price := ENNReal.ofReal
      (ρ^word.degree * (Real.sqrt (R j))^word.degree * R j^(ordinaryJetOrder word.dirs + 2) / (R j)^2)
    have hPricePos : price ≠ 0 := by
      apply ENNReal.ofReal_ne_zero_iff.mpr
      have := hR j
      positivity
    have hInv := ENNReal.inv_ne_top.mpr hPricePos
    refine ⟨price⁻¹ * B, ENNReal.mul_lt_top hInv.lt_top hB, ?_⟩
    filter_upwards [hFamily] with L hL
    have hLpos : 0 < L.val := L.property
    let hTpos : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hLpos⟩
    let _ := hTpos
    have hRT := mul_pos (hR j) hTpos.out
    let : Fact (0 < R j*T L) := ⟨hRT⟩
    let track := nativeEarlierJoinTrack (fun a => {birth a with measure := A L a}) D g L.val
      start (fun j k => {ordinary j k with measure := O L j k}) n
    obtain ⟨e, he⟩ := nativeEarlierJoinMovingTrack_eq_torus birth D g L.val start ordinary (A L) (O L) n
    have hw (b : (V n).1) (hb : e (e.symm a) = b) :
        track.2 (e.symm a) = {((V n).2 b) with measure := U L n b} := by
      subst b
      exact he (e.symm a)
    have hAt : price * mass j L (U L n a) ≤ B := by
      apply le_trans ?_ hL
      rw [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left hRT]
      refine le_trans ?_ (ENNReal.le_tsum (e.symm a))
      change _ ≤ nativeJetMass (T L) κ ρ (R j) (R j) (track.2 (e.symm a)).dirs
        (track.2 (e.symm a)).measure
      rw [hw a (e.apply_symm_apply a)]
      exact le_rfl
    have hUndo := mul_le_mul' (show price⁻¹ ≤ price⁻¹ from le_rfl) hAt
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hPricePos ENNReal.ofReal_ne_top, one_mul] at hUndo
  intro n
  induction n with
  | zero => exact fun a => ⟨hBirth a,hPlaneBirth a⟩
  | succ n ih =>
    rintro ⟨a,p⟩
    let j := start+n
    let root := (V n).2 a
    let scale := (nativeDivisor D g j)⁻¹^(root.degree/2)
    let : Nonempty (Fin root.degree ⊕ Fin 2) := ⟨.inr 0⟩
    obtain ⟨hLim,hPlane⟩ := ih a
    obtain ⟨B,hB,hRootPrice⟩ := hPrice n a
    have hScale (L : Side) (μ : VM root.degree 2) :
        mass j L (scale • μ) = ‖scale‖ₑ * mass j L μ :=
      weightedVariation_smul _ _ _
    have hScalePlane (μ : VM root.degree 2) :
        planeMass j (scale • μ) = ‖scale‖ₑ * planeMass j μ :=
      weightedVariation_smul _ _ _
    let B' := ‖scale‖ₑ * (B + planeMass j root.measure)
    have hB' : B' < ⊤ := ENNReal.mul_lt_top enorm_lt_top (ENNReal.add_lt_top.mpr ⟨hB,hPlane⟩)
    have hRootPlane (L : Side) : mass j L root.measure ≤ planeMass j root.measure := by
      let : Fact (0 < R j*T L) := ⟨mul_pos (hR j)
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      exact lintegral_mono fun y => referencePlanar_torusSteinerWeight_le_planar _ κ hκ _
    have hScaledPrice : ∀ᶠ L in l,
        mass j L (scale • U L n a) ≤ B' ∧ mass j L (scale • root.measure) ≤ B' := by
      filter_upwards [hRootPrice] with L hL
      simp only [hScale]
      exact ⟨mul_le_mul' le_rfl (hL.trans le_self_add), mul_le_mul' le_rfl ((hRootPlane L).trans le_add_self)⟩
    have hScaledLimit : Tendsto (fun L => mass j L (scale • U L n a - scale • root.measure)) l (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul (a := ‖scale‖ₑ) hLim (Or.inr enorm_ne_top)
      rw [mul_zero] at h
      refine h.congr fun L => ?_
      change ‖scale‖ₑ * mass j L (U L n a - root.measure) = _
      exact (hScale L _).symm.trans (congrArg (mass j L) (smul_sub scale (U L n a) root.measure))
    choose C hC hBounds using hOrdPrice j
    have hStep := hChild i g j κ hκ hCap (hRatio j (Nat.le_add_right ..))
      (ordinary j) root (fun L => U L n a) (fun L k => O L j k) B' C hB' hC
      (by
        change planeMass j (scale • root.measure) < ⊤
        rw [hScalePlane]
        exact ENNReal.mul_lt_top enorm_lt_top hPlane) (hPlaneOrd j)
      hScaledPrice hBounds hScaledLimit (hOrd j) p
    let word := (V (n+1)).2 ⟨a,p⟩
    let : Nonempty (Fin word.degree ⊕ Fin 2) := ⟨.inr 0⟩
    obtain ⟨Bnext,hBnext,hNext⟩ := hPrice (n+1) ⟨a,p⟩
    have half : R j / 2 = R (start+(n+1)) := by
      change ((2 : ℝ)^(start+n))⁻¹ / 2 = ((2 : ℝ)^(start+(n+1)))⁻¹
      rw [← Nat.add_assoc, pow_succ, mul_inv_rev]
      ring
    have hOut := earlierJoinPlaneWord_at_halfScale Tpos hT (R j) κ (hR j) hκ
      (fun L => U L (n+1) ⟨a,p⟩) word.measure Bnext hBnext hStep
    have hNext' : ∀ᶠ L in l,
        (let : Fact (0 < (R j/2)*(Tpos L).val) := ⟨mul_pos (half_pos (hR j)) (Tpos L).property⟩
         ∫⁻ y, referenceUV_torusSteinerWeight ((R j/2)*(Tpos L).val) κ ((R j/2) • y)
           ∂(U L (n+1) ⟨a,p⟩).variation) ≤ Bnext := by
      convert hNext using 2 <;> simp only [half, mass, Tpos]
    obtain ⟨hOutLimit,hOutPlane,_⟩ := hOut hNext'
    exact ⟨by convert hOutLimit using 2 <;> simp only [half, mass, Tpos, word],
      by simpa only [half, planeMass] using hOutPlane⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
