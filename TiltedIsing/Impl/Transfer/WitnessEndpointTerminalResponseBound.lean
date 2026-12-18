-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingTerminalSelectedMoment
public import TiltedIsing.Impl.Transfer.OneInsertionRgLastMode
public import TiltedIsing.Impl.Transfer.WitnessEndpointActualScalarHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import all TiltedIsing.Impl.Transfer.LastModeMovingTerminalConnected
import all TiltedIsing.Impl.Transfer.WitnessEndpointMovingTerminalActive
import all TiltedIsing.Impl.Transfer.LastModeMovingCausalActiveReadout
import all TiltedIsing.Impl.Transfer.WitnessEndpointConnectedShell
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Analysis.Normed.Ring.Units

/-! # Bounds for the marked response of the stopped chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped FirstSourceGaussianBanach Topology

set_option backward.isDefEq.respectTransparency false in
private theorem witnessEndpoint_terminalResponse_le_fixed (m : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
      ∀ (g : Fin m → ℂ), (∀ i, ‖g i‖ ≤ B) →
        ∀ U V : Algebra (m + 2), ‖U‖ < η →
        let terminal := finiteVolumeShellMoment (Matrix.diagonal g)
          (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
          (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2)))
        ‖Ring.inverse (terminal (NormedSpace.exp U)) *
          terminal (NormedSpace.exp U * V)‖ ≤ K * ‖V‖ := by
  let ξ := lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2))
  let ψ := lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2))
  obtain ⟨A, hA, hmoment⟩ := lastMode_terminalPartialMoment_bound ξ ψ B hB
  have hinv : ContinuousAt (Ring.inverse : Algebra 2 → Algebra 2) 1 :=
    NormedRing.inverse_continuousAt (1 : (Algebra 2)ˣ)
  obtain ⟨r, hr, hInv⟩ := (Metric.continuousAt_iff.mp hinv) 1 zero_lt_one
  have hexp : ContinuousAt (NormedSpace.exp : Algebra (m + 2) → Algebra (m + 2)) 0 :=
    (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Algebra (m + 2))).continuousAt
  obtain ⟨η, hη, hExp⟩ := (Metric.continuousAt_iff.mp hexp) (min 1 (r / A))
    (lt_min zero_lt_one (div_pos hr hA))
  refine ⟨η, 4 * A, hη, by positivity, ?_⟩
  intro g hg U V hU terminal
  let W := NormedSpace.exp U
  have hW : ‖W - 1‖ < min 1 (r / A) := by
    simpa only [dist_eq_norm, sub_zero, NormedSpace.exp_zero] using
      hExp (x := U) (by simpa only [dist_zero_right] using hU)
  have hWnorm : ‖W‖ ≤ 2 := by
    calc
      ‖W‖ = ‖(W - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖W - 1‖ + ‖(1 : Algebra (m + 2))‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith [hW.trans_le (min_le_left _ _)]
  have hlinear (Z : Algebra (m + 2)) : ‖terminal Z‖ ≤ A * ‖Z‖ := hmoment g hg Z
  have hdiff : terminal W - 1 = terminal (W - 1) := by
    conv_lhs => rw [← lastMode_terminalPartialMoment_one (Matrix.diagonal g) ξ ψ]
    simp only [terminal, finiteVolumeShellMoment, map_sub, ξ, ψ]
  have hdist : dist (terminal W) 1 < r := by
    rw [dist_eq_norm, hdiff]
    exact (hlinear (W - 1)).trans_lt (by
      have h := (lt_div_iff₀ hA).mp (hW.trans_le (min_le_right _ _))
      simpa only [mul_comm] using h)
  have hinvNorm : ‖Ring.inverse (terminal W)‖ ≤ 2 := by
    have h := hInv (x := terminal W) hdist
    rw [dist_eq_norm, Ring.inverse_one] at h
    calc
      ‖Ring.inverse (terminal W)‖ = ‖(Ring.inverse (terminal W) - 1) + 1‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖Ring.inverse (terminal W) - 1‖ + ‖(1 : Algebra 2)‖ := norm_add_le _ _
      _ ≤ 2 := by rw [norm_one]; linarith
  calc
    _ ≤ ‖Ring.inverse (terminal W)‖ * ‖terminal (W * V)‖ := norm_mul_le _ _
    _ ≤ 2 * (A * (‖W‖ * ‖V‖)) := mul_le_mul hinvNorm
      ((hlinear _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hA.le))
      (norm_nonneg _) (by norm_num)
    _ ≤ 2 * (A * (2 * ‖V‖)) := by gcongr
    _ = (4 * A) * ‖V‖ := by ring

set_option backward.isDefEq.respectTransparency false in
private theorem witnessEndpoint_terminalResponse_le (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
      ∀ m ≤ b, ∀ (g : Fin m → ℂ), (∀ i, ‖g i‖ ≤ B) →
        ∀ U V : Algebra (m + 2), ‖U‖ < η →
        let terminal := finiteVolumeShellMoment (Matrix.diagonal g)
          (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
          (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2)))
        ‖Ring.inverse (terminal (NormedSpace.exp U)) *
          terminal (NormedSpace.exp U * V)‖ ≤ K * ‖V‖ := by
  induction b with
  | zero =>
    obtain ⟨η, K, hη, hK, h⟩ := witnessEndpoint_terminalResponse_le_fixed 0 B hB
    refine ⟨η, K, hη, hK, ?_⟩
    intro m hm
    have hm0 := Nat.eq_zero_of_le_zero hm
    subst m
    exact h
  | succ b ih =>
    obtain ⟨η, K, hη, hK, h⟩ := ih
    obtain ⟨η', K', hη', hK', h'⟩ := witnessEndpoint_terminalResponse_le_fixed (b + 1) B hB
    refine ⟨min η η', max K K', lt_min hη hη', hK.trans_le (le_max_left _ _), ?_⟩
    intro m hm g hg U V hU
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · exact (h m (Nat.le_of_lt_succ hm) g hg U V (hU.trans_le (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (h' g hg U V (hU.trans_le (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

set_option backward.isDefEq.respectTransparency false in
/-- The scalar correction and the scalar-free remainder of the actual
terminal marked quotient are linear in the rescaled endpoint norm.
The same restriction and field multiplier act on the unmarked
interaction and the marked endpoint. A stopped endpoint bound of order
`q * N ^ (-κ)` and a shell-scalar bound of order `q` give the two
last-mode estimates with constants uniform in the stopped grid
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_terminalChartResponse_le_of_rescaledEndpoint
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧
      ∀ {d m : ℕ}, m ≤ b → ∀ (e : Fin (m + 2) ↪ Fin d)
        (v : Fin d → ℂ) (active : Finset (Fin d))
        (c : ℂ) (g : Fin m → ℂ) (Y : Algebra d),
        (∀ i, i ∉ Set.range (e ∘ Fin.castAdd 2) → v i = 0) →
        (∀ i, i ∉ active → v i = 0) →
        (∀ i, ‖g i‖ ≤ B) →
        (∀ i, c ^ 2 * g i = v (e (Fin.castAdd 2 i))) →
        (∀ i : Fin 2, e (Fin.natAdd m i) ∈ active) →
        IsNilpotent Y →
        ∀ (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
          (f : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
          (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (J : ℕ),
        let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f A Z₀ Q₀ J
        let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
        let read := ExteriorAlgebra.map ((diracScalarGeneratorMap c id id).comp
          (lastModeGridRestriction e))
        let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id
          (c • lastModeGridRestriction (e ∘ Fin.natAdd m))
        let Q := Ring.inverse (terminal (IsNilpotent.exp Y)) *
          terminal (E (IsNilpotent.exp Y) * E R)
        ‖read Y‖ < η →
        let residual := witnessLastModeAlgebraMass (Q - grassmannScalarPart 2 Q • 1)
        let scalar := grassmannScalarPart d
          (witnessEndpointShellHistory C (fun _ => LinearMap.id) f A Z₀ Q₀ J)
        (‖grassmannScalarPart 2 Q‖ + residual ≤ K * ‖read (E R)‖) ∧
        ∀ q N κ Cscalar Cendpoint : ℝ, 0 ≤ q → 1 ≤ N → 0 ≤ κ → 0 ≤ Cendpoint →
          ‖scalar‖ ≤ Cscalar * q →
          ‖read (E R)‖ ≤ Cendpoint * q * N ^ (-κ) →
          ‖scalar + grassmannScalarPart 2 Q‖ ≤ (Cscalar + K * Cendpoint) * q ∧
          residual ≤ K * Cendpoint * q * N ^ (-κ) := by
  classical
  obtain ⟨η, A, hη, hA, hbound⟩ := witnessEndpoint_terminalResponse_le b B hB
  let scalar := (grassmannScalarPart 2).toContinuousLinearMap
  let coord (I : Finset (Fin 4)) := ((monomialBasis 2).coord I).toContinuousLinearMap
  let center : Algebra 2 →L[ℂ] Algebra 2 := ContinuousLinearMap.id ℂ _ -
    scalar.smulRight (1 : Algebra 2)
  let L := 1 + ‖scalar‖ + ∑ I : Finset (Fin 4), ‖(coord I).comp center‖
  have hL : 0 < L := by unfold L; positivity
  refine ⟨η, L * A, hη, mul_pos hL hA, ?_⟩
  intro d m hm e v active c g Y hv hvactive hg hscale hselected hY C f correction Z₀ Q₀ J
    R E read terminal Q hsmall residual accumulated
  let ψ := lastModeGridRestriction (e ∘ (Fin.natAdd m : Fin 2 → Fin (m + 2)))
  have hψ₀ : ψ.comp (finiteVolumeActiveModeProjection active) = ψ :=
    gridRestriction_comp_active _ _ hselected
  have hψ : (c • ψ).comp (finiteVolumeActiveModeProjection active) = c • ψ := by
    rw [LinearMap.smul_comp, hψ₀]
  have hprod : terminal (E (IsNilpotent.exp Y) * E R) =
      terminal (IsNilpotent.exp Y * E R) := by
    let p := finiteVolumeActiveModeProjection active
    have hEE : E (E R) = E R := by
      change (ExteriorAlgebra.map p).comp (ExteriorAlgebra.map p) R = ExteriorAlgebra.map p R
      rw [ExteriorAlgebra.map_comp_map, finiteVolumeActiveModeProjection_comp active active (fun _ h => h)]
    calc
      _ = terminal (E (IsNilpotent.exp Y * E R)) := by rw [map_mul, hEE]
      _ = _ := (witnessEndpoint_terminalMoment_project active v (c • ψ)
        hvactive hψ (IsNilpotent.exp Y * E R)).symm
  let small := finiteVolumeShellMoment (Matrix.diagonal g)
    (lastModeGridRestriction (Fin.castAdd 2 : Fin m → Fin (m + 2)))
    (lastModeGridRestriction (Fin.natAdd m : Fin 2 → Fin (m + 2)))
  have hrescale (Z : Algebra d) : terminal Z = small (read Z) :=
    lastMode_terminalSelectedMoment_rescale e v hv c g hscale Z
  have hExp : read (IsNilpotent.exp Y) = NormedSpace.exp (read Y) := by
    rw [IsNilpotent.map_exp hY]
    exact (endpoint_exp_eq_nilpotent_exp _ (hY.map read)).symm
  have hQ : ‖Q‖ ≤ A * ‖read (E R)‖ := by
    change ‖Ring.inverse (terminal (IsNilpotent.exp Y)) *
      terminal (E (IsNilpotent.exp Y) * E R)‖ ≤ _
    rw [hprod, hrescale (IsNilpotent.exp Y), hrescale (IsNilpotent.exp Y * E R), map_mul, hExp]
    exact hbound m hm g hg _ _ hsmall
  have hmass : ‖grassmannScalarPart 2 Q‖ + residual ≤ (L * A) * ‖read (E R)‖ := by
    calc
      _ = ‖scalar Q‖ + ∑ I : Finset (Fin 4), ‖((coord I).comp center) Q‖ := rfl
      _ ≤ ‖scalar‖ * ‖Q‖ + ∑ I : Finset (Fin 4), ‖(coord I).comp center‖ * ‖Q‖ :=
        add_le_add (scalar.le_opNorm Q) (Finset.sum_le_sum fun I _ => ((coord I).comp center).le_opNorm Q)
      _ ≤ L * ‖Q‖ := by
        rw [← Finset.sum_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
      _ ≤ L * A * ‖read (E R)‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hQ hL.le
  refine ⟨hmass, ?_⟩
  intro q N κ Cscalar Cendpoint hq hN hκ hCendpoint hacc hendpoint
  have h := hmass.trans (mul_le_mul_of_nonneg_left hendpoint (mul_pos hL hA).le)
  have hres : 0 ≤ residual := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpow : N ^ (-κ) ≤ 1 := by
    rw [← Real.rpow_zero N]
    exact Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr hκ)
  constructor
  · have hsmallScalar := (le_add_of_nonneg_right hres).trans h
    have hcap : (L * A) * (Cendpoint * q * N ^ (-κ)) ≤ (L * A) * Cendpoint * q := by
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hpow
    calc
      _ ≤ ‖accumulated‖ + ‖grassmannScalarPart 2 Q‖ := norm_add_le _ _
      _ ≤ Cscalar * q + (L * A) * Cendpoint * q :=
        add_le_add hacc (hsmallScalar.trans hcap)
      _ = _ := by ring
  · exact ((le_add_of_nonneg_left (norm_nonneg _)).trans h).trans_eq (by ring)

end TiltedIsing.Impl.Transfer
