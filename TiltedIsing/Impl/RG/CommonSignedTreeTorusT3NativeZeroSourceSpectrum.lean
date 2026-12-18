-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSource
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceCharacters
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import TiltedIsing.Impl.Sector.FreeCentralSectorWindingParity
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantCompactGeometry
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledFramedReadout
import Mathlib.Tactic

/-! # Uniform spectral estimates at the native terminal modes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Transfer Dimers

/-- Four-character reconstruction holds on all sufficiently large native
tori of the prescribed shape bound. The threshold is independent of the
weights. -/
theorem physicalT3_fourCharacterReconstruction_of_shape
    (hparity : HoneycombTorusParitySignInput) (H : ℝ) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ w : LiquidHoneycombWeights, RgFourCharacterReconstruction T w := by
  obtain ⟨N₀, hinj⟩ := freeSectorQuotientNeighbor_injective_of_shape H
  exact ⟨N₀, fun T hshape hN w => rgFourCharacterReconstruction_of_windingParity
    hparity w (hinj T hN hshape)⟩

/-- The selected packet's exact-zero family uses the witness and the
positive scale already supplied by that packet. The smallness guards
are those of its exact-zero construction. -/
private noncomputable def nativeExactZeroFamily
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (hs : s.val ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source)
    (hb : b ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) :
    DressedDispersionSourceExactZeroFamily :=
  ⟨(P.fast i).source, s, b, P.hb, hs, hb⟩

/-- Uniform spectral constants for the native stop on a supplied
packet with the exact-zero scale guards. The selected modes are those
of `PhysicalT3TerminalGeometry`, in native order. The determinant
threshold and the lower and upper symbol constants precede the weight,
source parameter, torus, and native enumeration. -/
theorem physicalT3_nativeSpectrum_of_exactZeroGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (H : ℝ) (hH : 0 < H)
    (hs : ∀ i, s.val ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source)
    (hb : ∀ i, b ≤ dressedDispersionFamilyExactZeroScale (P.fast i).source) :
    ∃ c L Cdet : ℝ, 0 < c ∧ 0 < L ∧ 0 < Cdet ∧ ∃ N₀ : ℕ,
      ∀ (i : W.weights) (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar),
      let A := movingNativeChart (P.O i z)
      let D := rgDressedFourierDispersion (sourceFastSetup (P.fast i) z)
      let p w := rgFourierProjection (A.shell.p w)
      (∀ k, D k = 0 ↔ k = p 0 ∨ k = p 1) ∧
      2 * s.val ≤ dist (p 0) (p 1) ∧
      (∀ k, c * min (dist k (p 0)) (dist k (p 1)) ≤ ‖D k‖ ∧
        ‖D k‖ ≤ L * min (dist k (p 0)) (dist k (p 1))) ∧
      (∀ w q, ‖localDispersion A.shell w q - linearDispersion A.shell w q‖ ≤ L * ‖q‖^2) ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (G : CoefficientRgSampledPhysicalGrid T)
        (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
        (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi : ℝ),
        PhysicalT3TerminalGeometry G A u selected J lo hi →
        let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
        let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis)
          (rgKasteleynModeShift T G.twist) D (mode 0) (mode 1)
        let M := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
        Cdet⁻¹ * M ≤ ‖Dt‖ ∧ ‖Dt‖ ≤ Cdet * M := by
  let K := pressureWeightCoordinates '' W.weights
  let weight (i : W.weights) : K := ⟨pressureWeightCoordinates i.val, ⟨i.val, i.property, rfl⟩⟩
  let F (i : W.weights) := nativeExactZeroFamily P i (hs i) (hb i)
  have hchart (i : W.weights) : (F i).source.chart =
      kasteleynFamilyChart (weight i).val.toLiquidHoneycombWeights := rfl
  obtain ⟨c, hc, hlow⟩ := rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloor
    K (hmsosCanonicalSampledWeights_compact W) weight F s.val s.property (fun _ => le_rfl) hchart
  obtain ⟨L, hL, hjet⟩ := rgDressedFourierDispersion_jets_of_kasteleynScaleFloor
    weight F s.val s.property (fun _ => le_rfl) hchart
  let I := Σ i : W.weights, DressedSourceParameter (F i).s₀.val (F i).bStar
  let Q (a : I) := (F a.1).physicalSetup a.2
  have hsep (a : I) := rgDressedFourierDispersion_separation_of_scaleFloor
    (F a.1) s.val le_rfl a.2
  have hsmooth (a : I) : ContDiff ℝ 3 (physicalDressedDispersion (Q a)) := by
    obtain ⟨_, _, _, _, hh, _⟩ := (F a.1).toSmall.physicalDressedDispersion_uniformGevreyTwo
    exact (hh a.2).of_le (by simp)
  have hhigh (a : I) := rgDressedFourierDispersion_globalUpper_of_fderivBound (Q a)
    hL.le ((hsmooth a).differentiable (by norm_num))
    (fun k => by simpa only [Q, norm_iteratedFDeriv_one] using hjet a.1 a.2 k 1 (by norm_num))
    ((rgDressedFourierDispersion_zero_iff (F a.1) a.2 _).2 (Or.inl rfl))
    ((rgDressedFourierDispersion_zero_iff (F a.1) a.2 _).2 (Or.inr rfl))
  obtain ⟨Cdet, hCdet, N₀, hdet⟩ := rgDressedDeletedDeterminant_comparison_of_commonBounds
    Q H hH (mul_pos (by norm_num) s.property) hc hL.le hL hsep
    (fun a k => hlow a.1 a.2 k) hhigh
    (fun a => rgDressedFourierDispersion_continuous (F a.1) a.2) hsmooth
    (fun a => hjet a.1 a.2)
  refine ⟨c, L, Cdet, hc, hL, hCdet, N₀, ?_⟩
  intro i z A D p
  let a : I := ⟨i, z⟩
  have hcenters : A.shell.p = physicalDispersionPointCoordinates (Q a) := (P.chart i z).2.1
  have hp : p 0 = rgFourierProjection (physicalDispersionPlusCenter (Q a)) := by
    change rgFourierProjection (A.shell.p 0) = _
    rw [hcenters]
    rfl
  have hm : p 1 = rgFourierProjection (physicalDispersionMinusCenter (Q a)) := by
    change rgFourierProjection (A.shell.p 1) = _
    rw [hcenters]
    rfl
  refine ⟨fun k => ?_, ?_, fun k => ?_, fun w q => ?_, ?_⟩
  · rw [hp, hm]
    exact rgDressedFourierDispersion_zero_iff (F i) z k
  · rw [hp, hm]
    exact hsep a
  · rw [hp, hm]
    exact ⟨hlow i z k, hhigh a k⟩
  · have hSymbol : A.shell.D = physicalDressedDispersion (Q a) := funext (P.chart i z).2.2.1
    have hJet₂ x : ‖iteratedFDeriv ℝ 2 A.shell.D x‖ ≤ L := by
      rw [hSymbol]
      exact hjet i z x 2 (by norm_num)
    have h := infrared_quadratic_taylor_bound A.shell.D_gevreyTwo.1 L hL.le hJet₂ (A.shell.p w) q
    rw [A.shell.zero, sub_zero, (A.shell.hasDifferential w).fderiv] at h
    exact h
  · intro T hshape hN G u selected J lo hi hGeo mode Dt M
    have h := hdet a (rgKasteleynModeTorus T)
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) hN
      (rgKasteleynModeShift T G.twist) (mode 0) (mode 1)
      (hp ▸ hGeo.selectedNearest 0) (hm ▸ hGeo.selectedNearest 1)
    dsimp only at h
    have hv : rgTorusVolume (rgKasteleynModeTorus T) = rgTorusVolume T :=
      rgKasteleynModeBasis_volume T.basis
    rw [hv] at h
    exact h

/-- The good-twist margin and the bounded bare coefficients follow from
the two-sided symbol estimates at the same nearest modes. The mesh
radius fits within half of the center separation and the finite-size
quadratic error fits within half of the good-twist margin. -/
theorem physicalT3_nativeBareBounds_of_spectralBounds
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData)
    (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)
    (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi H L c d : ℝ)
    (hGeo : PhysicalT3TerminalGeometry G A u selected J lo hi)
    (hlo : 0 < lo) (hshape : rgTorusShapeNorm T ≤ H) (hH : 0 < H)
    (hL : 0 < L) (hc : 0 < c) (hd : A.shell.dStar.val ≤ d)
    (hz : ∀ k, ‖physicalShellRatio (u J).1 k‖ ≤ 1 / 4) :
    let p w := rgFourierProjection (A.shell.p w)
    let q w := physicalT3NativeMomentum G A (selected w)
    let mode w := rgFourierProjection (A.shell.p w + q w)
    let bare w := (T.scale : ℂ) * (physicalT3TerminalDenominator G A J (u J).1 (selected w) /
      (1 + KernelChart.z (u J).1))
    let g := c * (Real.pi / (4 * H))
    let K := (2 * Real.pi) * H * L
    let Cq := L * ((2 * Real.pi) * H)^2 * (Real.sqrt (d / lo) + 1)
    let e := Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ)
    2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) < dist (p 0) (p 1) →
    Cq * e ≤ g →
    (∀ w, ‖localDispersion A.shell w (q w) - linearDispersion A.shell w (q w)‖ ≤ L * ‖q w‖^2) →
    (∀ w, let m := min (dist (mode w) (p 0)) (dist (mode w) (p 1));
      c * m ≤ ‖localDispersion A.shell w (q w)‖ ∧ ‖localDispersion A.shell w (q w)‖ ≤ L * m) →
    0 < g ∧ mode 0 ≠ mode 1 ∧ ∀ w,
      ‖bare w - (T.scale : ℂ) * localDispersion A.shell w (q w)‖ ≤ Cq * e ∧
      ‖(T.scale : ℂ) * localDispersion A.shell w (q w)‖ ≤ K ∧ ‖bare w‖ ≤ K + g ∧
      (Real.pi / (2 * H * T.scale) ≤ dist (mode w) (p w) → g ≤ ‖bare w‖) := by
  intro p q mode bare g K Cq e hsep hSmall hTaylor hSymbol
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hq w : ‖q w‖ = dist (mode w) (p w) := by
    have hProjection := physicalT3_nativeGrid_projection_and_distance G A (selected w)
    dsimp only at hProjection
    rw [hGeo.2.2.2.1.1 w] at hProjection
    rw [← hProjection.1] at hProjection
    exact hProjection.2
  have hRadius w : dist (mode w) (p w) ≤ ((2 * Real.pi) * H) / (T.scale : ℝ) := by
    rw [← hq]
    simpa only [mul_div_assoc] using (hGeo.2.2.2.1.coveringRadius hshape w).1
  have hmin w : min (dist (mode w) (p 0)) (dist (mode w) (p 1)) = dist (mode w) (p w) := by
    have hTriangle (a b : Fin 2) :
        dist (p a) (p b) ≤ dist (mode a) (p a) + dist (mode a) (p b) := by
      rw [dist_comm (mode a) (p a)]
      exact dist_triangle _ _ _
    have hSepRadius : 2 * (((2 * Real.pi) * H) / (T.scale : ℝ)) < dist (p 0) (p 1) := by
      simpa only [mul_div_assoc] using hsep
    fin_cases w
    · apply min_eq_left
      change dist (mode 0) (p 0) ≤ dist (mode 0) (p 1)
      have h₀ := hRadius 0
      linarith [hTriangle 0 1]
    · apply min_eq_right
      change dist (mode 1) (p 1) ≤ dist (mode 1) (p 0)
      have h₁ := hRadius 1
      rw [dist_comm (p 0) (p 1)] at hSepRadius
      linarith [hTriangle 1 0]
  have hC : L * ((2 * Real.pi) * H)^2 * (Real.sqrt (A.shell.dStar.val / lo) + 1) * e ≤ Cq * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd hlo.le)) le_rfl) (by positivity))
      (Real.rpow_nonneg hN.le _)
  refine ⟨by dsimp only [g]; positivity, hGeo.selectedModes_ne_of_centerSeparation hshape hsep, ?_⟩
  intro w
  have hError := (physicalT3_selectedBareQuadratic_sub_dispersion_le_of_geometry G A u selected J
    lo hi H L hGeo hlo hshape hL.le hz w (hTaylor w)).trans hC
  have hUpper : ‖(T.scale : ℂ) * localDispersion A.shell w (q w)‖ ≤ K := by
    rw [norm_mul, Complex.norm_natCast]
    have hh := (hSymbol w).2
    rw [hmin] at hh
    calc
      _ ≤ (T.scale : ℝ) * (L * (((2 * Real.pi) * H) / (T.scale : ℝ))) :=
        mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left (hRadius w) hL.le)) hN.le
      _ = K := by
        dsimp only [K]
        field_simp [hN.ne']
  refine ⟨hError, hUpper, ?_, fun hGood => ?_⟩
  · have h := norm_add_le (bare w - (T.scale : ℂ) * localDispersion A.shell w (q w))
      ((T.scale : ℂ) * localDispersion A.shell w (q w))
    rw [sub_add_cancel] at h
    linarith [hError.trans hSmall]
  · have hh := (hSymbol w).1
    rw [hmin, ← hq] at hh
    exact (physicalT3_selectedBareQuadratic_lower_of_goodTwist G A u selected J lo hi H L c
      hGeo hlo hshape hH hL.le hc hz w (hTaylor w) hh (hC.trans hSmall) hGood).2

/-- Both finite-size guards for the good-twist estimate can be met by a
common size threshold chosen from the shape cap, center separation,
bare quadratic error constant, and good-twist margin. -/
theorem physicalT3_nativeGoodTwist_sizeThreshold
    (H σ Cq g : ℝ) (hσ : 0 < σ) (hg : 0 < g) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ T.scale →
      2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) < σ ∧
      Cq * Real.rpow (T.scale : ℝ) (-1 / 2 : ℝ) ≤ g := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (4 * Real.pi * H / σ) ((Cq / g)^2))
  refine ⟨N₀, fun T hN => ?_⟩
  have hN' : (N₀ : ℝ) ≤ T.scale := by exact_mod_cast hN
  have hSize := hN₀.trans_le hN'
  have hPos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  constructor
  · have h : 4 * Real.pi * H < σ * (T.scale : ℝ) := by
      rw [mul_comm σ]
      exact (div_lt_iff₀ hσ).mp ((le_max_left _ _).trans_lt hSize)
    rw [show 2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) =
      4 * Real.pi * H / (T.scale : ℝ) by ring]
    exact (div_lt_iff₀ hPos).mpr h
  · have h := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hSize.le)
    change Cq * (T.scale : ℝ) ^ (-1 / 2 : ℝ) ≤ g
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hPos.le,
      ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hPos)).mpr (by
      rw [mul_comm g]
      exact (div_le_iff₀ hg).mp h)

end TiltedIsing.Impl.RG.Packet3
