-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorF54Mass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SectorTransfer
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMarkedDegreeReserve
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2PreparedMass
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # Sourced preparation at the fixed degree weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Weak51
open scoped ENNReal

/-- At a near-unit divisor, the spending of the field and engineering
weights together is bounded by `11/15` per outgoing field. Halving the
scale costs four in the engineering prefactor. -/
private theorem sector_normalize_halfScale_of_nearUnit
    (K : SourceWord → Raw) {m : ℕ} (typ : Fin m → Fin 3)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (ζ : ℂ) (hζ : ‖ζ-1‖ ≤ 1/96)
    (h : Summable (correctionSectorRow K typ κ (11*ρ/15) s)) :
    let f := correctionSectorRow (fun w => sourceRGRawNormalize ζ (K w))
      typ κ ρ (s/2)
    Summable f ∧ (∑' z, f z) ≤ 4 * ∑' z, correctionSectorRow K typ κ (11*ρ/15) s z := by
  intro f
  have hNorm := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hNorm
  have hζpos : 0 < ‖ζ‖ := by linarith only [hNorm, hζ]
  let b := (11/15 : ℝ) * Real.sqrt 2
  have hb₀ : 0 ≤ b := by dsimp [b]; positivity
  have hbSq : b^2 = 242/225 := by
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb : 1 ≤ b := by
    by_contra! h
    nlinarith only [hbSq, h, mul_nonneg hb₀ (sub_nonneg.mpr h.le)]
  have hζ' : ‖ζ‖⁻¹ ≤ b^2 := by
    apply (inv_le_iff_one_le_mul₀ hζpos).mpr
    rw [hbSq]
    linarith only [hNorm, hζ]
  have hle (z : Σ k, CorrectionPositiveWord k m) :
      f z ≤ 4 * correctionSectorRow K typ κ (11*ρ/15) s z := by
    let n := z.1+2
    let a := Prod.fst ∘ z.2.1.val
    let x := Prod.snd ∘ z.2.1.val
    let e := List.ofFn fun j => (selectedPatchFourierCoord (z.2.2 j),typ j)
    let D := Metric.diam (Set.range (rgIntegerDisplacement ∘ x) ∪
      Set.range (rgIntegerDisplacement ∘ z.2.2))
    have hPower : ‖ζ‖⁻¹^(n/2) ≤ b^n := calc
      _ ≤ (b^2)^(n/2) := pow_le_pow_left₀ (by positivity) hζ' _
      _ = b^(2*(n/2)) := by rw [pow_mul]
      _ ≤ b^n := pow_le_pow_right₀ hb (by omega)
    have hweight : (ρ * Real.sqrt (s/2))^n * ‖ζ‖⁻¹^(n/2) ≤
        (11*ρ/15 * Real.sqrt s)^n := by
      calc
        _ ≤ (ρ * Real.sqrt (s/2))^n * b^n := mul_le_mul_of_nonneg_left hPower (by positivity)
        _ = _ := by
          rw [← mul_pow, Real.sqrt_div hs.le]
          congr 1
          dsimp [b]
          field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : 0 < (2 : ℝ))]
    have hW :
        (s/2)^jetWordOrder a * Real.exp (κ*Real.sqrt (s/2*D)) ≤
          s^jetWordOrder a * Real.exp (κ*Real.sqrt (s*D)) := by
      have hD : 0 ≤ D := Metric.diam_nonneg
      gcongr <;> linarith
    have hscale (v u : ℝ) (hu : 0 < u) :
        v^n * u ^ ((n : ℝ)/2-2) = (v * Real.sqrt u)^n / u^2 := by
      rw [← initialOutgoingEngineering_eq _ hu, mul_pow]
      ring
    change ρ^n * (s/2)^((n:ℝ)/2-2) *
        ((s/2)^jetWordOrder a * Real.exp (κ*Real.sqrt (s/2*D)) / (n.factorial : ℝ) *
          ‖ζ⁻¹^(n/2) * K e n a x‖) ≤
      4 * ((11*ρ/15)^n * s^((n:ℝ)/2-2) *
        (s^jetWordOrder a * Real.exp (κ*Real.sqrt (s*D)) / (n.factorial : ℝ) *
          ‖K e n a x‖))
    rw [hscale _ _ (by positivity),hscale _ _ hs,norm_mul,norm_pow,norm_inv]
    calc
      _ = 4 * (((ρ * Real.sqrt (s/2))^n * ‖ζ‖⁻¹^(n/2)) / s^2 *
        ((s/2)^jetWordOrder a * Real.exp (κ*Real.sqrt (s/2*D)) / (n.factorial : ℝ) *
          ‖K e n a x‖)) := by ring
      _ ≤ _ := by gcongr
  have hS := (h.mul_left 4).of_nonneg_of_le
    (physicalT2_sectorRow_nonneg _ typ (by positivity) (by positivity)) hle
  exact ⟨hS,(hS.tsum_le_tsum hle (h.mul_left 4)).trans_eq (tsum_mul_left ..)⟩

private theorem singletonBilinear_mass_finite_of_sector {p : Fin 2 → ℝ × ℝ}
    (W : SourceWord → Raw) (hCov : PhysicalT2SourceCovariant p W)
    (r : Fin 3) {κ ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (h : Summable (correctionSectorRow W (fun _ : Fin 1 => r) κ ρ s)) :
    sourceBilinearMass κ s (bilinear (0,r) (W [(0,r)])) < ⊤ := by
  have h₀ := physicalT2_sectorRow_nonneg W (fun _ : Fin 1 => r) (κ := κ) hρ.le hs
  have h₂ := ((summable_sigma_of_nonneg h₀).mp h).1 0
  exact (physicalT2_bilinearMass_iff_sector hCov r κ hρ hs).mpr h₂

private theorem sourceInput_succ_bilinearMass_finite_of_remainder (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ) (e : CoefficientRgEdge)
    (κ : ℝ)
    (hR : sourceBilinearMass κ (infraredScale A.shell (k+1))
      (sourceBilinearF54Remainder (physicalNativeShellChart A) (k+1)
        (bilinear e (orderedField ((physicalKernelChart A false).pair (PhysicalT2BulkHistory.state A V k).1)
          (sourceInput A V K k) [e]))) < ⊤) :
    sourceBilinearMass κ (infraredScale A.shell (k+1)) (bilinear e (sourceInput A V K (k+1) [e])) < ⊤ := by
  let C := physicalKernelChart A false
  let W := orderedField (C.pair (PhysicalT2BulkHistory.state A V k).1) (sourceInput A V K k)
  let ζ := PhysicalT2BulkHistory.divisor A V k
  have he := physicalT2_sourceRemainder A k e (W [e])
  rw [← he] at hR
  have hNorm := physicalT2_bilinear_normalize e (C.sourceR (k+1) e (W [e])) ζ
    κ (infraredScale A.shell (k+1)) hR
  rw [sourceInput_succ_cons A V K k e []]
  exact physicalT2_bilinear_add e _ _ _ _ hNorm (physicalT2_localMass_finite e _ κ)

private theorem sourceInput_succ_singleton_higherSector (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ) (e : CoefficientRgEdge)
    (n : ℕ) (hn : n ≠ 0) (a : Fin (n+2) → JetLeg) (x : Fin (n+2) → Pt) :
    sourceInput A V K (k+1) [e] (n+2) a x =
      sourceRGRawNormalize (PhysicalT2BulkHistory.divisor A V k)
        (orderedField ((physicalKernelChart A false).pair (PhysicalT2BulkHistory.state A V k).1)
          (sourceInput A V K k) [e]) (n+2) a x := by
  have hne : n+2 ≠ 2 := by omega
  rw [sourceInput_succ_cons A V K k e []]
  simp only [KernelChart.sourceR, sourceLocal, liftBilinear, sourceRGRawSector,
    dite_eq_right hne, sourceRGRawNormalize, sourceRGRawAdd, sourceRGRawSub, sub_self, add_zero]

/-- The sourced preparation uses the same fixed degree weight after a
near-unit field conversion. The singleton bilinear uses the separate
 mass estimate. -/
private theorem positiveSectors_succ_of_orderedMass_at_fixedWeight (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (k : ℕ)
    {κ ρ : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let D := physicalNativeShellChart A
    let u := (PhysicalT2BulkHistory.state A V k).1
    let U := sourceInput A V K k
    let W := orderedField ((physicalKernelChart A false).pair u) U
    let s := infraredScale D.shell k
    let t := infraredScale D.shell (k+1)
    let ζ := PhysicalT2BulkHistory.divisor A V k
    (∀ B : SourceBilinearKernel, sourceBilinearMass κ s B < ⊤ →
      sourceBilinearMass κ t (sourceBilinearF54Remainder D (k+1) B) < ⊤) →
    ‖ζ-1‖ ≤ 1/96 →
    PhysicalT2SourceCovariant A.shell.p U →
    (∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow W typ κ (11*ρ/15) s)) →
    ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
      Summable (correctionSectorRow (sourceInput A V K (k+1)) typ κ ρ t) := by
  intro D u U W s t ζ hF54 hζ hCov hW m hm typ
  have hs : 0 < s := div_pos A.shell.dStar.property (by positivity)
  have ht : t = s/2 := infraredScale_succ D.shell _
  let Knext := sourceInput A V K (k+1)
  let L (w : SourceWord) := sourceRGRawNormalize ζ (W w)
  have hL : Summable (correctionSectorRow L typ κ ρ t) := by
    rw [ht]
    exact (sector_normalize_halfScale_of_nearUnit W typ hκ hρ hs ζ hζ (hW typ)).1
  have hCarry (e : CoefficientRgEdge) (f : CoefficientRgEdge) (es : SourceWord) :
      Knext (e::f::es) = L (e::f::es) :=
    sourceInput_succ_cons A V K k e (f::es)
  by_cases hm1 : m = 1
  · subst m
    let e : CoefficientRgEdge := (0, typ 0)
    have htyp : typ = fun _ => e.2 := funext fun i => congrArg typ (Subsingleton.elim i 0)
    have hW₁ : Summable (correctionSectorRow W (fun _ : Fin 1 => typ 0) κ (11*ρ/15) s) := by
      rw [← htyp]
      exact hW typ
    have hB : sourceBilinearMass κ s (bilinear e (W [e])) < ⊤ :=
      singletonBilinear_mass_finite_of_sector W (hCov.orderedField _) (typ 0) (by positivity) hs hW₁
    have hBi : sourceBilinearMass κ t (bilinear e (Knext [e])) < ⊤ :=
      sourceInput_succ_bilinearMass_finite_of_remainder A V K k e κ (hF54 _ hB)
    have ht' : 0 < t := ht.symm ▸ half_pos hs
    have hz := (physicalT2_bilinearMass_iff_sector
      (sourceInput_covariant_succ A V K k hCov) (typ 0) κ hρ ht').mp hBi
    rw [← htyp] at hz
    refine physicalT2_sector_ignore_two typ κ hρ.le ht' Knext L ?_ hz hL
    intro w hlen n hn a x
    cases w with
    | nil => simp at hlen
    | cons e' es =>
      cases es with
      | nil => exact sourceInput_succ_singleton_higherSector A V K k e' n hn a x
      | cons f fs => rw [hCarry]
  · rw [physicalT2_sector_replace_positive typ κ ρ t Knext L]
    · exact hL
    · intro w hlen
      cases w with
      | nil => simp at hlen; omega
      | cons e es =>
        cases es with
        | nil => simp at hlen; exact (hm1 hlen.symm).elim
        | cons f fs => exact hCarry e f fs

/-- The positive source sectors propagate at the original field and
spatial weights with the working Gram reserve. The only loss before
preparation is the field conversion already paid by the retained-slot
count. The same sampler handles the singleton at all depths. -/
theorem positiveSectors_succ_of_incomingBudget_at_fixedWeight :
    ∃ κCap > (0 : ℝ), ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
      (K : PosWord → Raw) (k : ℕ) {κ ρ c₁ cΓ cP η ε : ℝ},
      0 < κ → κ ≤ κCap → 0 < ρ → 0 ≤ c₁ → 0 < cΓ →
      4*(Real.sqrt cΓ/ρ) ≤ 1/4 →
      let D := physicalNativeShellChart A
      let t := infraredScale D.shell k
      let u := (PhysicalT2BulkHistory.state A V k).1
      let g := (physicalKernelChart A false).pair u
      let U := sourceInput A V K k
      ‖PhysicalT2BulkHistory.divisor A V k - 1‖ ≤ 1/96 →
      SourceMergerRowBounds (sourceRGRescaledPairing g t) κ t c₁ cΓ cP →
      PhysicalT2SourceCovariant A.shell.p U →
      IncomingBudget A V K κ ρ c₁ cΓ η ε k →
      ∀ {m : ℕ}, 0 < m → ∀ typ : Fin m → Fin 3,
        Summable (correctionSectorRow (sourceInput A V K (k+1)) typ κ ρ
          (infraredScale D.shell (k+1))) := by
  obtain ⟨κCap, hκCap, hF54⟩ := uniformF54_mass_finite_succ
  refine ⟨κCap, hκCap, ?_⟩
  intro A V K k κ ρ c₁ cΓ cP η ε hκ hκCap' hρ hc₁ hcΓ hGram
    D t u g U hζ G hCov hBudget m hm typ
  obtain ⟨⟨x, _, hSmall, _, _, hOrdinary⟩, hSectors⟩ := hBudget.2.2.2
  refine positiveSectors_succ_of_orderedMass_at_fixedWeight A V K k hκ.le hρ
    (hF54 κ hκ hκCap' D k) hζ hCov ?_ hm typ
  intro m' typ'
  have hMass := physicalT3_emittedEnvelope_summable_of_degreeReserve G hc₁ hcΓ hρ hGram hSmall
    U hCov.norm_translate (fun _ => hSectors _) hOrdinary typ'
  exact (physicalT2_orderedField_mass_of_envelope G hρ (by positivity) U U hCov.norm_translate
    (fun typ => hSectors _ typ) (fun _ _ _ _ => le_rfl) typ' hMass).2.1

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
