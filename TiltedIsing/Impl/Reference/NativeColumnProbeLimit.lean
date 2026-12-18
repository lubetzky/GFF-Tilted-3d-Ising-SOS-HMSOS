-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnContactError
public import TiltedIsing.Impl.Reference.NativeColumnEvolution
public import TiltedIsing.Impl.Reference.NativeLagPath
import TiltedIsing.Impl.Reference.NativeSeedProbeMass
import Mathlib.Tactic

/-! # Outgoing probe limits from the signed Taylor contact and transfer rows -/

public section

open Filter MeasureTheory Finset
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Exact transfer rows and a uniform noncontact budget give the vanishing
corner error in the large-period limit. The signed contact is the actual
Taylor contact at the active pair. -/
theorem nativeOutgoingProbe_tendsto_of_transferReads_and_contact
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : ℝ → NativePositionWords labels) (x : ∀ L, Alg (irDim (packet7InitialRadius D) L))
    (κ ρ B : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hd : nativeDivisor D g (j+1) ≠ 0)
    {α : ℝ → ℂ} {v : ℂ} (hα : Tendsto α atTop (𝓝 v)) :
    let c := packet7InitialRadius D
    let T (L : ℝ) := c / 2 * L
    let R : ℝ := ((2 : ℝ)^j)⁻¹
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    (∀ᶠ L in atTop, ∃ hL : 0 < L,
      haveI : Fact (0 < T L) := ⟨mul_pos (packet7C3_selectedTopCarrier D).1 hL⟩
      haveI : Fact (0 < R * T L) := ⟨mul_pos hR Fact.out⟩
      haveI : Fact (0 < (R/2) * T L) := ⟨mul_pos (half_pos hR) Fact.out⟩
      let Y := nativeReceivingRemainder D g w L j (x L)
      let Q := nativeReceivingLowModeProjection c L (j+1)
      let rows := nativePositionColumnRowsT labels D g w j L (U L) (x L)
      α L = nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
        (nativePositionTrimGeometryT (T L) R hR) (nativeDivisor D g j)
        (nativeDivisor D g (j+1)) (U L) 1 (nativePositionLocalPairColors (decide (w = 1))) ∧
      nativeChargeMap c L Y = Y ∧
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL Y = (Complex.I * ((w : ℤ) : ℂ)) • Y ∧
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a (new.colors 1 l)
          (new.directions 1 l) (nativePositionShellRowsT_withContacts labels D g j L (U L) 1 l)))
          (read (Q (nativeReceivingTransfer D g L j (x L))))) ∧
      (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
        ∀ b : NativePositionLocalLabel 1, l ≠ .contact b},
        nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 l.val) (rows 1 l.val)) ≤
          ENNReal.ofReal B) →
    Tendsto (fun L => nativeOutgoingProbe D g w L (j+1) (nativeReceivingTransfer D g L j (x L)))
      atTop (𝓝 (v / nativeSourceUnitAtomAmplitude D g (j+1))) := by
  intro c T R a new hR hRows
  apply nativeProbe_tendsto_of_bareContact_and_cornerError (C := 12 * (ρ^2)⁻¹ * B)
    (nativeSourceUnitAtomAmplitude_ne_zero D g (j+1) hd) (by positivity) hα
  intro η hη
  have hη' : 0 < min η 1 := lt_min hη zero_lt_one
  filter_upwards [hRows, eventually_nativeColumn_cornerGuards D j hη'] with L hData hCorners
  obtain ⟨hL, hEq, hCharge, hTurn, hReads, hMass⟩ := hData
  let : Fact (0 < T L) := ⟨mul_pos (packet7C3_selectedTopCarrier D).1 hL⟩
  let : Fact (0 < R * T L) := ⟨mul_pos hR Fact.out⟩
  let : Fact (0 < (R/2) * T L) := ⟨mul_pos (half_pos hR) Fact.out⟩
  rw [hEq]
  exact (nativeOutgoingProbe_contactError_norm_le_of_transferReads labels D g w j L hL
    κ ρ (min η 1) B hκ hρ hη'.le (min_le_right _ _) hB (U L) (x L)
    hCorners.2.2.1 hCorners.2.2.2 hd hCharge hTurn hReads hMass).trans
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))

/-- Convergence of the calibrated finite probe identifies its limit
with the actual plane readout. The nonzero divisors undo calibration
and outgoing normalization before taking the raw probe limit. -/
private theorem nativeFiniteDensity_tendsto_actual_of_tendsto
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hcal : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (hdiv : nativeDivisor D g j ≠ 0)
    (hfield : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j ≠ 0)
    {v : ℂ} (hv : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop (𝓝 v)) :
    Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop
      (𝓝 (packet7C3ComplexDensity D g j w)) := by
  let ζ := nativeDivisor D g j
  let q₀ := packet7C3ComplexOutgoingDensity D g 0 w
  have hraw : Tendsto (fun L : ℝ => nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
      (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        (packet7InitialRadius D) packet7Gaussian g w w j L)) atTop (𝓝 (ζ * q₀ * v)) :=
    (hv.const_mul (ζ * q₀)).congr fun L => by
      dsimp only [nativeFiniteDensity, nativeOutgoingProbe, nativeCalibratedInsertion]
      simp only [LinearMap.smul_apply, map_smul, smul_eq_mul, ζ, q₀]
      field_simp
  exact nativeFiniteDensity_tendsto_of_probe D g w j hfield hraw

/-- Signed column limits propagate the native density limit from the restart
and give the exact signed recursion. An eventual bound on the same combined
columns gives the lag estimate in that recursion. -/
theorem nativeSignedRows_and_lag_le_of_column_limits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {k : ℕ → ℕ → ℂ} {u : ℕ → ℂ}
    {C θ : ℝ}
    (hcal : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (hdiv : ∀ j, nativeDivisor D g j ≠ 0)
    (hzero : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L 0) atTop
      (𝓝 (packet7C3ComplexDensity D g 0 w)))
    (hk : ∀ j t, t ≤ j → Tendsto (fun L : ℝ => nativeBirthColumn D g w L j t) atTop
      (𝓝 (k j t)))
    (hu : ∀ j, Tendsto (fun L : ℝ => nativeInitialColumn D g w L j) atTop (𝓝 (u j)))
    (hcol : ∀ j t, t ≤ j → ∀ᶠ L : ℝ in atTop,
      ‖nativeBirthColumn D g w L j t +
          (if t = 0 then nativeInitialColumn D g w L j else 0)‖ ≤ C * θ ^ (j - t)) :
    let q := fun j => packet7C3ComplexDensity D g j w
    let K := fun j l => k j (j - l) + if l = j then u j else 0
    (∀ j, Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop (𝓝 (q j))) ∧
    (∀ j, q (j + 1) = nativeCarry D j g * q j +
      ∑ l ∈ range (j+1), K j l * q (j - l)) ∧
    ∀ j l, l ≤ j → ‖K j l‖ ≤ C * θ^l := by
  intro q K
  have hfield (j : ℕ) : gmt20NativeField (packet7C3Parameters D) packet7C3UVProfile
      (packet7InitialRadius D) packet7Gaussian g j ≠ 0 := by
    unfold gmt20NativeField
    rw [packet7C3_bareField_eq_one, Complex.ofReal_one, one_mul]
    exact prod_ne_zero_iff.mpr fun j _ => hdiv j
  have hq (j : ℕ) : Tendsto (fun L : ℝ => nativeFiniteDensity D g w L j) atTop (𝓝 (q j)) := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => exact hzero
      | succ j =>
        have hPrev (t : ℕ) (ht : t ≤ j) := ih t (Nat.lt_succ_of_le ht)
        have hSum := tendsto_finsetSum (range (j+1)) (fun t ht =>
          (hk j t (Nat.le_of_lt_succ (mem_range.mp ht))).mul
            (hPrev t (Nat.le_of_lt_succ (mem_range.mp ht))))
        have h := ((hPrev j le_rfl).const_mul (nativeCarry D j g)).add hSum |>.add (hu j)
        exact nativeFiniteDensity_tendsto_actual_of_tendsto D g w (j+1)
          hcal (hdiv (j+1)) (hfield (j+1))
          (h.congr fun L => (nativeFiniteDensity_succ_eq_receiving_rows D g w L j).symm)
  exact ⟨hq, nativeComplexDensity_succ_of_receiving_limits D g w hcal hq hk hu,
    nativeLag_le_of_eventually_column_le D g w hk hu hcol⟩

end TiltedIsing.Impl.Reference.Packet7R1
