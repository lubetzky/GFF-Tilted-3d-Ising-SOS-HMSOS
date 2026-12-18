-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointMovingPrefixQuotient
public import TiltedIsing.Impl.Transfer.WitnessEndpointActualScalarHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import TiltedIsing.Impl.Transfer.WitnessLastModeEndpointDegrees
import TiltedIsing.Impl.Transfer.WitnessEndpointConnectedHistoryParity
import TiltedIsing.Impl.Transfer.WitnessEndpointShellParity
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.Grassmann.Even
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import all TiltedIsing.Impl.Transfer.WitnessEndpointCausalChartUnits
import all TiltedIsing.Impl.Transfer.WitnessEndpointShellParity

/-! # The normalized endpoint after the masked terminal contraction -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

private theorem witnessEndpoint_terminalMoment_project {d : ℕ}
    (active : Finset (Fin d)) (v : Fin d → ℂ)
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2)
    (hv : ∀ i, i ∉ active → v i = 0)
    (hψ : ψ.comp (finiteVolumeActiveModeProjection active) = ψ)
    (Y : Algebra d) :
    finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ Y =
      finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
        (ExteriorAlgebra.map (finiteVolumeActiveModeProjection active) Y) := by
  let p := finiteVolumeActiveModeProjection active
  have hp : p.comp p = p := finiteVolumeActiveModeProjection_comp active active (fun _ h => h)
  rw [← finiteVolumeShellMoment_diagonal_project_noise active v hv,
    ← finiteVolumeShellMoment_diagonal_project_noise active v hv ψ (ExteriorAlgebra.map p Y),
    ← finiteVolumeShellMoment_restrict, hψ, hp]

set_option backward.isDefEq.respectTransparency false in
/-- The terminal partial moment of the actual bare-marked pencil factors
with its own zero-mark moment. Its scalar includes the accumulated shell
increments and the terminal vacuum contraction of the active scalar-free
endpoint. The remaining endpoint has only degrees two and four
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_markedTerminal_eq_of_activeHistory {d : ℕ}
    (bareCov : Matrix (Fin d) (Fin d) ℂ)
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (f : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (X Qgrid : Algebra d) (J : ℕ)
    (active : Finset (Fin d)) (v : Fin d → ℂ)
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2)
    (hv : ∀ i, i ∉ active → v i = 0)
    (hψ : ψ.comp (finiteVolumeActiveModeProjection active) = ψ)
    (hX : GrassmannEven X) (hQgrid : GrassmannEven Qgrid) :
    let bare := finiteVolumeShellMoment bareCov LinearMap.id LinearMap.id
    let Z₀ := bare X
    let Q₀ := Ring.inverse Z₀ * bare (X * Qgrid)
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f A Z₀
    let unmarked := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A Z₀ J
    let marked t := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A
      (bare (X * (1 + t • Qgrid))) J
    let full := witnessEndpointShellHistory C (fun _ => LinearMap.id) f A Z₀ Q₀ J
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let centered := E (witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f A Z₀ Q₀ J)
    let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
    IsUnit Z₀ →
    (∀ j ≤ J, GrassmannEven (Z j)) →
    (∀ j < J, IsNilpotent (A j) ∧ GrassmannEven (A j) ∧
      IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (Z j * IsNilpotent.exp (A j)))) →
    IsUnit (terminal unmarked) →
    let Q := Ring.inverse (terminal unmarked) * terminal (E unmarked * centered)
    let c := grassmannScalarPart d full + grassmannScalarPart 2 Q
    let R := Q - grassmannScalarPart 2 Q • 1
    (∀ t : ℂ, terminal (marked t) = terminal unmarked * (1 + t • (c • 1 + R))) ∧
      ∀ I : Finset (Fin 4), (monomialBasis 2).coord I R ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  intro bare Z₀ Q₀ Z unmarked marked full E centered terminal hbare hZ hA hunit Q c R
  let p := finiteVolumeActiveModeProjection active
  have hterminal (Y : Algebra d) : terminal Y = terminal (E Y) := by
    exact witnessEndpoint_terminalMoment_project active v ψ hv hψ Y
  have hcenter : E full = centered + grassmannScalarPart d full • 1 := by
    obtain ⟨he, hz⟩ := witnessEndpoint_actualHistory_eq_scalarShells_of_units
      C (fun _ => LinearMap.id) f A Z₀ Q₀ J (fun j hj => (hA j hj).2.2)
    change full = _ at he
    change grassmannScalarPart d _ = 0 at hz
    have scalar_one (a : ℂ) : grassmannScalarPart d (a • 1) = a := by
      rw [grassmannScalarPart_eq_augmentation]
      simp
    conv_lhs => rw [he, map_add, map_smul, map_one]
    rw [he, map_add, hz, zero_add, scalar_one]
  have hbareQ : GrassmannEven Q₀ := by
    have h := witnessEndpoint_gaussianStep_even_of_even bareCov LinearMap.id LinearMap.id 0 X
      Qgrid (by simpa only [IsNilpotent.exp_zero, mul_one] using hbare) IsNilpotent.zero
      (by simp [grassmannEven_iff_parityMap]) hX hQgrid
    dsimp only [witnessEndpointGaussianStep] at h
    rw [← map_mul] at h
    change GrassmannEven (Ring.inverse (bare (X * IsNilpotent.exp 0)) *
      bare (Qgrid * (X * IsNilpotent.exp 0))) at h
    simpa only [IsNilpotent.exp_zero, mul_one, (hQgrid.commute X).eq] using h
  have hcenterEven : GrassmannEven centered := by
    have h := witnessEndpoint_scalarFreeHistory_even_of_units C (fun _ => LinearMap.id) f A Z₀ Q₀
      hbareQ J (fun j hj => hZ j hj.le) hA J le_rfl
    rw [grassmannEven_iff_parityMap]
    change parityMap _ (ExteriorAlgebra.map p _) = _
    rw [parityMap_exteriorMap, (grassmannEven_iff_parityMap _).mp h]
  have hU : GrassmannEven (E unmarked) := by
    have h := witnessUnnormalizedShellHistory_eq_prod_of_nonzero C
      (fun _ => LinearMap.id) f A Z₀ J (by
        intro j hj
        rw [grassmannScalarPart_eq_augmentation]
        exact ((hA j hj).2.2.map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)).ne_zero)
    change unmarked = _ at h
    rw [grassmannEven_iff_parityMap]
    change parityMap _ (ExteriorAlgebra.map p unmarked) = _
    rw [parityMap_exteriorMap, h, map_smul, (grassmannEven_iff_parityMap _).mp (hZ J le_rfl)]
  have hB : GrassmannEven Q := by
    have hu : IsUnit (terminal (E unmarked)) := (hterminal unmarked) ▸ hunit
    have h := witnessEndpoint_gaussianStep_even_of_even (Matrix.diagonal v) LinearMap.id ψ
      0 (E unmarked) centered (by simpa only [IsNilpotent.exp_zero, mul_one] using hu)
      IsNilpotent.zero (by simp [grassmannEven_iff_parityMap]) hU hcenterEven
    dsimp only [witnessEndpointGaussianStep] at h
    rw [← map_mul] at h
    change GrassmannEven (Ring.inverse (terminal (E unmarked * IsNilpotent.exp 0)) *
      terminal (centered * (E unmarked * IsNilpotent.exp 0))) at h
    rw [IsNilpotent.exp_zero, mul_one, (hcenterEven.commute (E unmarked)).eq,
      ← hterminal] at h
    exact h
  constructor
  · intro t
    have he := witnessEndpoint_markedGridPrefix_eq_quotient_of_units bareCov C f A X Qgrid J
      hbare hZ (fun j hj => (hA j hj).2.2) t
    change marked t = unmarked * (1 + t • full) at he
    have hdenom : terminal unmarked * Q = terminal (E unmarked * centered) :=
      Ring.mul_inverse_cancel_left _ _ hunit
    have haffine :
        terminal (unmarked * (1 + t • full)) =
          terminal unmarked + t • (terminal (E unmarked * centered) +
            grassmannScalarPart d full • terminal unmarked) := by
      rw [hterminal (unmarked * _), map_mul, map_add, map_one, map_smul, hcenter,
        mul_add, mul_one, mul_smul_comm, mul_add, mul_smul_comm, mul_one]
      simp only [terminal, finiteVolumeShellMoment, map_add, map_smul]
      change terminal (E unmarked) + t • (terminal (E unmarked * centered) +
        grassmannScalarPart d full • terminal (E unmarked)) = _
      rw [← hterminal unmarked]
      rfl
    rw [he, haffine, ← hdenom]
    have hc : c • (1 : Algebra 2) + R = Q + grassmannScalarPart d full • 1 := by
      dsimp only [c, R]
      rw [add_smul]
      abel
    rw [hc, mul_add, mul_one, mul_smul_comm, mul_add, mul_smul_comm, mul_one]
  · simpa only [ExteriorAlgebra.map_id, AlgHom.id_apply] using
      (witnessLastMode_endpointReadout_degrees LinearMap.id Q hB).2

set_option backward.isDefEq.respectTransparency false in
/-- For the bare-marked pencil the terminal denominator is a unit as soon
as the stopped unmarked chart has nonzero terminal vacuum coefficient.
The chart equality is needed only on the modes integrated or retained by
the terminal map. The scalar prefactor and the marked polynomial thus use
the same stopped history (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_markedTerminal_eq_of_activeChartVacuum {d : ℕ}
    (bareCov : Matrix (Fin d) (Fin d) ℂ)
    (C : ℕ → Matrix (Fin d) (Fin d) ℂ)
    (f : ℕ → GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (A : ℕ → Algebra d) (X Qgrid : Algebra d) (J : ℕ)
    (active : Finset (Fin d)) (v : Fin d → ℂ)
    (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace 2)
    (hv : ∀ i, i ∉ active → v i = 0)
    (hψ : ψ.comp (finiteVolumeActiveModeProjection active) = ψ)
    (hX : GrassmannEven X) (hQgrid : GrassmannEven Qgrid)
    (Y : Algebra d) (vacuum : ℂ) :
    let bare := finiteVolumeShellMoment bareCov LinearMap.id LinearMap.id
    let Z₀ := bare X
    let Q₀ := Ring.inverse Z₀ * bare (X * Qgrid)
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f A Z₀
    let unmarked := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A Z₀ J
    let marked t := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A
      (bare (X * (1 + t • Qgrid))) J
    let full := witnessEndpointShellHistory C (fun _ => LinearMap.id) f A Z₀ Q₀ J
    let E := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let centered := E (witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f A Z₀ Q₀ J)
    let terminal := finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
    IsUnit Z₀ →
    (∀ j ≤ J, GrassmannEven (Z j)) →
    (∀ j < J, IsNilpotent (A j) ∧ GrassmannEven (A j) ∧
      IsUnit (finiteVolumeShellMoment (C j) LinearMap.id (f j) (Z j * IsNilpotent.exp (A j)))) →
    E unmarked = Complex.exp vacuum • E (IsNilpotent.exp Y) →
    grassmannScalarPart 2 (terminal (IsNilpotent.exp Y)) ≠ 0 →
    let Q := Ring.inverse (terminal (IsNilpotent.exp Y)) *
      terminal (E (IsNilpotent.exp Y) * centered)
    let c := grassmannScalarPart d full + grassmannScalarPart 2 Q
    let R := Q - grassmannScalarPart 2 Q • 1
    IsUnit (terminal unmarked) ∧
      (∀ t : ℂ, terminal (marked t) =
        Complex.exp vacuum • (terminal (IsNilpotent.exp Y) * (1 + t • (c • 1 + R)))) ∧
      ∀ I : Finset (Fin 4), (monomialBasis 2).coord I R ≠ 0 → I.card = 2 ∨ I.card = 4 := by
  intro bare Z₀ Q₀ Z unmarked marked full E centered terminal hbare hZ hA hchart hvac Q c R
  have hterminal (B : Algebra d) : terminal B = terminal (E B) :=
    witnessEndpoint_terminalMoment_project active v ψ hv hψ B
  have hchartTerminal : terminal unmarked = Complex.exp vacuum • terminal (IsNilpotent.exp Y) := by
    rw [hterminal unmarked, hchart]
    change finiteVolumeShellMoment _ _ _ (Complex.exp vacuum • E (IsNilpotent.exp Y)) = _
    simp only [finiteVolumeShellMoment, map_smul]
    exact congrArg (Complex.exp vacuum • ·) (hterminal (IsNilpotent.exp Y)).symm
  have hshell j (hj : j < J) : grassmannScalarPart d
      (finiteVolumeShellMoment (C j) LinearMap.id (f j) (Z j * IsNilpotent.exp (A j))) ≠ 0 := by
    rw [grassmannScalarPart_eq_augmentation]
    exact ((hA j hj).2.2.map (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)).ne_zero
  have hEven : GrassmannEven unmarked := by
    change GrassmannEven (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A Z₀ J)
    rw [witnessUnnormalizedShellHistory_eq_prod_of_nonzero C (fun _ => LinearMap.id) f A Z₀ J hshell]
    exact (hZ J le_rfl).smul _
  have hunit : IsUnit (terminal unmarked) := by
    refine witnessEndpoint_even_isUnit_of_scalar_ne_zero _
      (endpoint_shellParity_fixed _ _ _ _ hEven) ?_
    rw [hchartTerminal, map_smul, smul_eq_mul]
    exact mul_ne_zero (Complex.exp_ne_zero _) hvac
  have hquotient : Ring.inverse (terminal unmarked) * terminal (E unmarked * centered) = Q := by
    have hlinear (b : ℂ) (B : Algebra d) : terminal (b • B) = b • terminal B := by
      simp only [terminal, finiteVolumeShellMoment, map_smul]
    have hz := (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero vacuum)).map
      (algebraMap ℂ (Algebra 2))
    dsimp only [Q]
    rw [hchartTerminal, hchart, smul_mul_assoc, hlinear, Algebra.smul_def, Algebra.smul_def,
      Ring.inverse_mul (Or.inl hz), mul_assoc, Ring.inverse_mul_cancel_left _ _ hz]
  obtain ⟨hmarked, hdegrees⟩ :=
    witnessEndpoint_markedTerminal_eq_of_activeHistory
      bareCov C f A X Qgrid J active v ψ hv hψ hX hQgrid hbare hZ hA hunit
  let Qactual := Ring.inverse (terminal unmarked) * terminal (E unmarked * centered)
  change Qactual = Q at hquotient
  let cactual := grassmannScalarPart d full + grassmannScalarPart 2 Qactual
  let Ractual := Qactual - grassmannScalarPart 2 Qactual • 1
  change (∀ t : ℂ, terminal (marked t) =
    terminal unmarked * (1 + t • (cactual • 1 + Ractual))) at hmarked
  change (∀ I : Finset (Fin 4), (monomialBasis 2).coord I Ractual ≠ 0 →
    I.card = 2 ∨ I.card = 4) at hdegrees
  rw [show cactual = c by dsimp only [cactual, c]; rw [hquotient],
    show Ractual = R by dsimp only [Ractual, R]; rw [hquotient]] at hmarked
  rw [show Ractual = R by dsimp only [Ractual, R]; rw [hquotient]] at hdegrees
  refine ⟨hunit, ?_, hdegrees⟩
  intro t
  rw [show terminal (marked t) = terminal unmarked * (1 + t • (c • 1 + R)) from hmarked t,
    hchartTerminal, smul_mul_assoc]

end TiltedIsing.Impl.Transfer
