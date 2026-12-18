-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeColumnContraction
public import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
import TiltedIsing.Impl.Reference.NativeSeedTransfer
import TiltedIsing.Impl.Reference.PositionTorusConnectedSeries
import TiltedIsing.Impl.Reference.PositionTorusDiracTrim
import Mathlib.Tactic

/-! # Centred birth from one unit atom at a uniform cost -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Once the ordinary and unit-atom rows read the actual transfer, the
centred birth is bounded by the ordinary activity times the exact unit
activity. Carry and proper unary rows vanish in the atom sector. -/
theorem selectedPositionTorusColumnBirth_mass_le_of_transferReads
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/201 → ‖nativeStepRatio D g (j+1)‖ ≤ 1/201 →
      ∀ {L : ℝ}, ∀ hL : 0 < L,
      ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
      ∀ κ ρ A : ℝ, 0 < κ → κ ≤ κ₀ → 0 < ρ → ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
      let T := c/2*L
      1 < R*T →
      (∀ n ∈ ({(0,0), (-1,0), (0,-1), (-1,-1)} : Finset (ℤ × ℤ)),
        n ∈ irModes c L ∧ planeNorm (adaptedMode L n) ≤ c / 2^(j+1)) →
      Real.pi/T ≤ (1/1000)*(R/2) →
      ∀ {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
        (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ l k, (ord.directions 0 l k).length ≤ 2) →
      (∀ l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(U₀ l).variation) < ⊤) →
      let E := nativeJetFamilyMass (ord.degree 0) T κ A R R (ord.directions 0) U₀
      E < ⊤ → ENNReal.ofReal θ * E ≤ 1/2 →
      let labels := nativeSeedLabels ord (decide (w = 1))
      let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
      let x := nativeSourceUnit D g w L j
      let Y := nativeReceivingRemainder D g w L j x
      nativeChargeMap c L Y = Y →
      packet7C3QuarterTurnMap (packet7InitialRadius_pos D) hL Y = (Complex.I * ((w : ℤ) : ℂ)) • Y →
      let Q := nativeReceivingLowModeProjection c L (j+1)
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q Z) = read Z) →
        HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a (new.colors 1 l)
          (new.directions 1 l) (nativePositionShellRowsT_withContacts labels D g j L U 1 l)))
          (read (Q (nativeReceivingTransfer D g L j x)))) →
      nativeJetFamilyMass (new.degree 1) T κ ρ (R/2) (R/2) (new.directions 1)
        (nativePositionColumnRowsT labels D g w j L U x 1) ≤
        (1 + ENNReal.ofReal (12 * (1/1000))) *
          (64 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θ *
            ENNReal.ofReal (A^2 / (c/2 * (packet7C3Parameters D).sqrtDisc)) * E) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hConn⟩ := selectedPositionTorusConnectedSeries_mass_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g w j D c R hz hz' L hL _ _ _ κ ρ A hκ hcap hρ hReserve T hRT hModes hπ I ord U₀
    hDirs hWin0 E hE hsmall labels U x Y hCharge hTurn Q a new hReads
  classical
  let u := nativeSourceUnitAtomAmplitude D g j
  let α : ∀ m, NativePositionLocalLabel m → ℂ := fun _ _ => 0
  let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
  let e (n : Fin 2) (l : nativeSeedIndex (I 0) n) :=
    nativeJetMass T κ A R R (labels.directions n l) (d n ^ (labels.degree n l/2) • U n l)
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hdiv := nativeDivisor_ne_zero_of_stepRatio_le D g j (hz.trans (by norm_num))
  have hE0 : (∑' l, e 0 l) = E := by
    simp only [e, d, ite_true, one_pow, one_smul] <;> rfl
  have hUnit : (∑' l, e 1 l) = ENNReal.ofReal (A^2 / (c/2 * (packet7C3Parameters D).sqrtDisc)) := by
    rw [show (∑' l, e 1 l) = e 1 PUnit.unit from (hasSum_unique (fun l : PUnit => e 1 l)).tsum_eq]
    exact nativeSourceUnitAtom_activity D g j hdiv T κ A R hR
  have hWin : ∀ n l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y) ∂(U n l).variation) < ⊤ := by
    intro n l
    fin_cases n
    · exact hWin0 l
    · change (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y)
        ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) u).variation) < ⊤
      rw [show (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (R • y)
        ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) u).variation) = ‖u‖ₑ from
        lintegral_torusSteinerWeight_dirac_zero ⟨.inr 0⟩ T κ R u]
      exact enorm_lt_top
  let B := 64 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θ *
    ENNReal.ofReal (A^2 / (c/2 * (packet7C3Parameters D).sqrtDisc)) * E
  let M (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
    nativeJetMass T κ ρ (R/2) (R/2) (new.directions 1 l)
      (nativePositionShellRowsT labels nativePositionLocalWordLabels D g j L U α 1 l)
  have hMass : (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      ∀ d : NativePositionLocalLabel 1, l ≠ .contact d}, M l.val) ≤ B := by
    rw [nativePositionShellLabel_tsum_noncontact labels 1 M]
    have hAtom := nativePositionShellRowsT_noncontact_mass_le_of_atoms labels nativePositionLocalWordLabels
      D g j L κ ρ hRT U α 1 (nativeSeedLabels_degree_one ord _) (nativeSeedLabels_not_irrelevant ord _)
      (fun _ => u) (nativeSeedWords_one ord _ U₀ u)
    refine hAtom.trans ?_
    have hGeom := hConn i g j (hz.trans (by norm_num)) hL κ hκ hcap labels U
      (nativeSeedLabels_directions_length_le ord _ hDirs) 1 ρ A hρ.le
      (by simpa only [show (1 : Fin 2) = 0 ↔ False by decide, ite_false, inv_one, norm_one] using hReserve)
      hWin (by change ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2; rwa [hE0])
    change _ ≤ 64 * ENNReal.ofReal (nativePositionTorusTrimCost κ) * ENNReal.ofReal θ *
      (∑' l, e 1 l) * (∑' l, e 0 l) at hGeom
    rwa [hUnit, hE0] at hGeom
  have hB : B < ⊤ := by
    dsimp only [B]
    exact ENNReal.mul_lt_top (by finiteness) hE
  refine nativePositionColumnRowsT_mass_le_of_noncontactBudget labels D g w j L hL κ ρ
    (1/1000) hκ.le hρ (by norm_num) U x hModes hπ hz' hCharge hTurn hReads hB ?_
  refine le_trans (le_of_eq ?_) hMass
  apply tsum_congr
  intro l
  dsimp only [M]
  rw [nativePositionColumnRowsT_eq_shellRowsT_of_noncontact labels D g w j L U x α l.val l.property]

/-- The active Taylor contact of a bare ordered pair atom is its
amplitude, with positive sign. -/
theorem nativePositionMarkedContactAmplitude_pairAtom
    (trim : NativePositionTrim 2 1 (fun _ => []))
    (T R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] (hR : 0 < R) (hRT : 1 < R*T)
    (χ : Bool) (u : ℂ) :
    nativePositionContactAmplitude (m := 1) trim (nativePositionTrimGeometryT T R hR)
      (nativePositionLocalPairColors χ) 1 (VectorMeasure.dirac 0 u)
      (nativePositionLocalPairColors χ) = u := by
  cases trim with
  | keep h => norm_num [ordinaryJetOrder] at h
  | quadratic _ hm _ => omega
  | slope _ hm _ => omega
  | quartic hf _ _ => omega
  | marked hf hm ho =>
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors χ
    have hs : nativePositionQuadraticContactSign b b (fun _ => []) (fun _ => []) = 1 := by
      dsimp only [b]
      cases χ <;> simp [nativePositionQuadraticContactSign, nativePositionLocalPairColors,
        nativePositionLocalColorIndex]
    have hread : nativePositionContactAmplitude (m := 1) (.marked hf hm ho) (nativePositionTrimGeometryT T R hR)
        b 1 (VectorMeasure.dirac 0 u) b =
        nativePositionQuadraticContactSign b b (fun _ => []) (fun _ => []) *
          nativePositionTrimFirstContact (nativePositionTrimGeometryT T R hR) (.inr (0 : Fin 1))
            (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) u) := by
      unfold nativePositionContactAmplitude
      rw [dite_eq_left (show 2 = nativePositionLocalWordLabels.degree 1 b from rfl)]
      simp only [inv_one, one_pow, one_mul, NativePositionTrim.contactAmplitudes,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rfl
    change nativePositionContactAmplitude (.marked hf hm ho) _ b 1 _ b = u
    rw [hread, hs, one_mul, nativePositionTrimFirstContact,
      nativePositionTrimGeometryT_firstSigned_dirac T R hR hRT,
      VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (Set.mem_univ _)]

/-- On the birth label, the direct carried atom has exactly the
outgoing unit amplitude multiplied by the native carry. -/
theorem nativeSeedLabels_activeCarryContact_eq
    {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (T : ℝ)
    [Fact (0 < T)] [Fact (0 < ((2 : ℝ)^j)⁻¹*T)]
    (hRT : 1 < ((2 : ℝ)^j)⁻¹*T)
    (hd : nativeDivisor D g j ≠ 0) (hd' : nativeDivisor D g (j+1) ≠ 0)
    (U₀ : ∀ l : I 0, VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let labels := nativeSeedLabels ord (decide (w = 1))
    let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
    let geom := nativePositionTrimGeometryT T ((2 : ℝ)^j)⁻¹ (inv_pos.mpr (pow_pos zero_lt_two _))
    let b : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
    (∑' l : nativeSeedIndex (I 0) 1, nativePositionContactAmplitude (nativePositionCarryTrim labels l)
      geom (labels.colors 1 l) 1
      ((nativeDivisor D g j)⁻¹ ^ (labels.degree 1 l/2) • U 1 l) b) =
      nativeCarry D j g * nativeSourceUnitAtomAmplitude D g (j+1) := by
  intro labels U geom b
  let term (l : nativeSeedIndex (I 0) 1) := nativePositionContactAmplitude (m := 1)
    (nativePositionCarryTrim labels (m := 1) l) geom (labels.colors 1 l) 1
    ((nativeDivisor D g j)⁻¹ ^ (labels.degree 1 l/2) • U 1 l) b
  have hsum := (hasSum_unique (fun l : PUnit => term l)).tsum_eq
  change (∑' l, term l) = _
  rw [show (∑' l, term l) = term PUnit.unit from hsum]
  dsimp only [term]
  have hpow : labels.degree 1 PUnit.unit / 2 = 1 := by
    change 2 / 2 = 1
    norm_num
  rw [hpow, pow_one]
  change nativePositionContactAmplitude (m := 1) (nativePositionCarryTrim labels (m := 1) PUnit.unit) geom b 1
    ((nativeDivisor D g j)⁻¹ • VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
      (nativeSourceUnitAtomAmplitude D g j)) b =
    nativeCarry D j g * nativeSourceUnitAtomAmplitude D g (j+1)
  rw [vectorMeasure_smul_dirac]
  let trim : NativePositionTrim 2 1 (fun _ => []) := nativePositionCarryTrim labels (m := 1) PUnit.unit
  refine (nativePositionMarkedContactAmplitude_pairAtom trim T ((2 : ℝ)^j)⁻¹
    (inv_pos.mpr (pow_pos zero_lt_two _)) hRT (decide (w = 1)) _).trans ?_
  simp only [nativeCarry, nativeSourceUnitAtomAmplitude, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hd, inv_mul_cancel₀ hd', one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
