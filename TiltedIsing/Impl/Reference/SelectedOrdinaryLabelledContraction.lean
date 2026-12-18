-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryCumulantJet
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLineJets
public import TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import all TiltedIsing.Impl.Reference.SelectedCenteredRestoredLine
import TiltedIsing.Impl.Reference.NativeUVInputC3Statement
import Mathlib.Tactic

/-! # Fourier factors on both endpoints of a native Wick line -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The conjugate Fourier orientations carry opposite derivative signs. -/
@[expose] noncomputable def nativeOrdinaryJetMultiplier
    (b : Bool) (dirs : List (ℝ × ℝ)) (p : ℝ × ℝ) : ℂ :=
  (dirs.map fun x => -Complex.I * (momentumPairing p (if b then x else -x) : ℂ)).prod

/-- The derivative factors can be extracted at an individual mode,
including at a mode where the unlabelled probe is zero. -/
theorem nativeOrdinaryOccurrenceJet_apply_mode
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (x : ℝ × ℝ)
    (k : Fin (irDim c L)) (p : Bool) :
    nativeOrdinaryOccurrenceJet c L T a β dirs x (phiIdx k p) =
      packet7C3RetainedPositionProbe c L T a β x (phiIdx k p) *
        nativeOrdinaryJetMultiplier β.2 dirs (adaptedMode T ((irEquiv c L).symm k).1.val) := by
  classical
  unfold nativeOrdinaryOccurrenceJet packet7C3RetainedPositionProbe
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : phiIdx (irEquiv c L j) (!β.2) = phiIdx k p
  · have hj : (irEquiv c L).symm k = j := by
      rw [← (phiIdx_inj.mp h).1, Equiv.symm_apply_apply]
    simp only [hj, nativeOrdinaryJetMultiplier]
    have hphase (v : ℝ × ℝ) :
        referenceDensityTorusRawFourierPhase T j.1.val v =
          -Complex.I * (momentumPairing (adaptedMode T j.1.val) v : ℂ) := rfl
    simp only [hphase]
    split_ifs <;> ring
  · simp [Ne.symm h]

/-- Both derivative lists land on the same oriented contracted line.
This identity keeps the exact phases before the residual Gram bound or
a spanning-line bound is applied. The multiplier can also carry the
first-order source mark of the covariance pencil. -/
theorem nativeOrdinaryOccurrenceJet_contract_of_multiplier
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L)
    (m : ℤˣ → ℝ × ℝ → ℂ) (χ ψ : Bool) (u v : ℝ × ℝ)
    (d e : List (ℝ × ℝ)) :
    let c := 2*s
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let M (w : ℤˣ) (p : ℝ × ℝ) :=
      nativeOrdinaryJetMultiplier true d p * m w p * nativeOrdinaryJetMultiplier false e p
    (∑ i, nativeOrdinaryOccurrenceJet c L T a (χ,true) d u (phiIdx i false) *
      (((L : ℂ)^2 / (s : ℂ)) *
        m ((irEquiv c L).symm i).2 (adaptedMode T ((irEquiv c L).symm i).1.val)) *
      nativeOrdinaryOccurrenceJet c L T a (ψ,false) e v (phiIdx i true)) =
      if χ = ψ then -(P.sqrtDisc : ℂ) *
        torusProbeKernel 2 T (M (if χ then 1 else -1)) (v-u) else 0 := by
  intro c T a M
  rw [← retainedProbe_contract_of_multiplier P s L hs hL M χ ψ u v]
  simp only [nativeOrdinaryOccurrenceJet_apply_mode]
  exact Finset.sum_congr rfl fun i _ => by dsimp only [M]; ring

/-- The ordinary native covariance with derivative labels on its two
restored occurrences. The dilation is applied to the derivative
multipliers as well as to the displacement. -/
theorem nativeOrdinaryOccurrenceJet_contract
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (χ ψ : Bool) (u v : ℝ × ℝ) (d e : List (ℝ × ℝ)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let M (w : ℤˣ) (p : ℝ × ℝ) :=
      nativeOrdinaryJetMultiplier true d (s⁻¹ • p) *
        P.shellMultiplier c j (nativeStepRatio D g j) w p *
        nativeOrdinaryJetMultiplier false e (s⁻¹ • p)
    (∑ i, nativeOrdinaryOccurrenceJet c L T a (χ,true) d u (phiIdx i false) *
      nativeReceivingCovariance D g L j i *
      nativeOrdinaryOccurrenceJet c L T a (ψ,false) e v (phiIdx i true)) =
      if χ = ψ then -(P.sqrtDisc : ℂ) / (s : ℂ) *
        torusProbeKernel c L (M (if χ then 1 else -1)) (s⁻¹ • (v-u)) else 0 := by
  intro P c s T a M
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  have hc : 2*s = c := by dsimp [s]; ring
  let m (w : ℤˣ) (q : ℝ × ℝ) := (s : ℂ) *
    P.shellMultiplier c j (nativeStepRatio D g j) w (s • q)
  have hC (i : Fin (irDim c L)) :
      nativeReceivingCovariance D g L j i =
        ((L : ℂ)^2 / (s : ℂ)) *
          m ((irEquiv c L).symm i).2 (adaptedMode T ((irEquiv c L).symm i).1.val) := by
    obtain ⟨k,rfl⟩ := (irEquiv c L).surjective i
    have h := nativeCenteredCovariancePencil_eq_multiplier D g 1 k.2 L j 0 0 _ k.1.property
    simp only [zero_mul, add_zero, mul_one] at h
    simp only [Equiv.symm_apply_apply, m, T]
    rw [h, ← nativeUVC3_adaptedMode_dilate s L hs hL]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
    rfl
  simp_rw [hC]
  have H := nativeOrdinaryOccurrenceJet_contract_of_multiplier P s L hs hL m χ ψ u v d e
  dsimp only at H
  rw [hc] at H
  rw [H]
  by_cases h : χ = ψ
  · simp only [h, ite_true]
    have hM (w : ℤˣ) (p : ℝ × ℝ) :
        nativeOrdinaryJetMultiplier true d p * m w p * nativeOrdinaryJetMultiplier false e p =
          (s : ℂ) * M w (s • p) := by
      simp only [M, m, inv_smul_smul₀ hs.ne']
      ring
    simp_rw [hM]
    rw [torusProbeKernel_dilate s L hs hL, hc]
    ring
  · simp only [h, ite_false]

/-- Coordinate lists give the monomial used by the spanning-line and
Gram estimates. The sign records which endpoint supplied the derivative. -/
theorem nativeOrdinaryJetMultiplier_units
    (b : Bool) (d : List (Fin 2)) (p : ℝ × ℝ) :
    nativeOrdinaryJetMultiplier b (d.map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)) p =
      (if b then (-1 : ℂ) else 1)^d.length *
        infraredMomentumPower (d.count 0) (d.count 1) p := by
  induction d with
  | nil => simp [nativeOrdinaryJetMultiplier, infraredMomentumPower]
  | cons i d ih =>
    change (-Complex.I * (momentumPairing p (if b then
      (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i
        else -(![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i) : ℂ)) *
      nativeOrdinaryJetMultiplier b (d.map (![(1,0),(0,1)] : Fin 2 → ℝ × ℝ)) p = _
    rw [ih]
    cases b <;> fin_cases i
    all_goals simp [momentumPairing, infraredMomentumPower, pow_succ]
    all_goals ring

/-- A rescaling of momentum scales each unit of derivative order once. -/
theorem nativeOrdinaryJetMultiplier_smul
    (b : Bool) (d : List (ℝ × ℝ)) (s : ℝ) (p : ℝ × ℝ) :
    nativeOrdinaryJetMultiplier b d (s • p) =
      (s : ℂ)^d.length * nativeOrdinaryJetMultiplier b d p := by
  induction d with
  | nil => simp [nativeOrdinaryJetMultiplier]
  | cons x d ih =>
    change (-Complex.I * (momentumPairing (s • p) (if b then x else -x) : ℂ)) *
      nativeOrdinaryJetMultiplier b d (s • p) = _
    rw [ih]
    simp only [nativeOrdinaryJetMultiplier, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ, momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_mul]
    ring

/-- The contracted coordinate labels give one differentiated position
line, with the orientation sign attached to the first probe. The
coefficient of the line includes the length conversion for each
derivative and the ordinary C.3 field normalization. -/
theorem nativeOrdinaryOccurrenceJet_contract_units
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    (j : ℕ) (χ ψ : Bool) (u v : ℝ × ℝ) (d e : List (Fin 2)) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    (∑ i, nativeOrdinaryOccurrenceJet c L T a (χ,true) (d.map E) u (phiIdx i false) *
      nativeReceivingCovariance D g L j i *
      nativeOrdinaryOccurrenceJet c L T a (ψ,false) (e.map E) v (phiIdx i true)) =
      if χ = ψ then
        (-(P.sqrtDisc : ℂ) / (s : ℂ)) *
          (((s : ℂ)⁻¹)^(d.length+e.length) * (-1 : ℂ)^d.length) *
          absorbedTorusShellCoordinate P c L j (nativeStepRatio D g j) (if χ then 1 else -1)
            (d.count 0+e.count 0) (d.count 1+e.count 1) (s⁻¹ • (v-u))
      else 0 := by
  intro P c s T a E
  rw [nativeOrdinaryOccurrenceJet_contract D g hL j χ ψ u v (d.map E) (e.map E)]
  by_cases h : χ = ψ
  · simp only [h, ite_true]
    have hM (w : ℤˣ) (p : ℝ × ℝ) :
        nativeOrdinaryJetMultiplier true (d.map E) (s⁻¹ • p) *
          P.shellMultiplier c j (nativeStepRatio D g j) w p *
          nativeOrdinaryJetMultiplier false (e.map E) (s⁻¹ • p) =
        (((s : ℂ)⁻¹)^(d.length+e.length) * (-1 : ℂ)^d.length) *
          (infraredMomentumPower (d.count 0+e.count 0) (d.count 1+e.count 1) p *
            P.shellMultiplier c j (nativeStepRatio D g j) w p) := by
      simp only [E, nativeOrdinaryJetMultiplier_smul, nativeOrdinaryJetMultiplier_units,
        Complex.ofReal_inv, List.length_map, ite_true, Bool.false_eq_true, ite_false, one_pow, one_mul,
        infraredMomentumPower, pow_add]
      ring
    let w : ℤˣ := if ψ then 1 else -1
    change (-(P.sqrtDisc : ℂ) / (s : ℂ)) * torusProbeKernel c L
      (fun p => nativeOrdinaryJetMultiplier true (d.map E) (s⁻¹ • p) *
        P.shellMultiplier c j (nativeStepRatio D g j) w p *
        nativeOrdinaryJetMultiplier false (e.map E) (s⁻¹ • p)) (s⁻¹ • (v-u)) = _
    simp_rw [hM]
    change _ = (-(P.sqrtDisc : ℂ) / (s : ℂ)) *
      (((s : ℂ)⁻¹)^(d.length+e.length) * (-1 : ℂ)^d.length) *
      absorbedTorusShellCoordinate P c L j (nativeStepRatio D g j) w
        (d.count 0+e.count 0) (d.count 1+e.count 1) (s⁻¹ • (v-u))
    simp only [torusProbeKernel, absorbedTorusShellCoordinate, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  · simp only [h, ite_false]

end TiltedIsing.Impl.Reference.Packet7R1
