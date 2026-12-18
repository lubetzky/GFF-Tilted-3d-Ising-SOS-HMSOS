-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingActiveClassReadout
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridHistory
import TiltedIsing.Impl.RG.CriticalFlowF54ClassStep
import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumBulkCorrection
import Mathlib.Tactic

/-! # The shift on the actual output cutoff -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The sampled output with the raw local jet restored differs from
the periodized raw output by a balanced shift that vanishes on the
adapted cutoff ball. This supplies the representative replacement in
the resummed history (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledTrim_shift_on_cutoff
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (hball : ∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell k →
      momentumNorm q ≤ W.radius)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    {U V : JetKernel W.fermiPoint}
    (h : U.LowEquivalent W.radius V) (hU : U.FiniteAt κ ρ s) (hV : V.FiniteAt κ ρ s)
    (hraw : (sourceRGRemainder (infraredScale D.shell k) U).FiniteAt κ ρ s)
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      (V.trim D.shell k).FiniteAt κ ρ s) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let phase (a : Fin 4) : AddChar Γ ℂ :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹ else
        τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    let hphase (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (γ : Γ) :
        ‖phase (a i.succ).1 γ‖ = 1 := by
      dsimp only [phase, AddChar.compAddMonoidHom_apply]
      split_ifs
      · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
      · exact hτ _ _
    let read := finiteVolumeBBFGridChartPolynomial Γ W.fermiPoint τ grid κ ρ s
    let trimmed := (V.trim D.shell k).periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      hphase κ ρ s hκ.le hρ hs htrim
    let jscale := infraredScale D.shell k
    let loc := JetKernel.localize W.fermiPoint jscale (U.localReadout jscale)
    let hloc : loc.FiniteAt κ ρ s :=
      (JetKernel.localize_isOnsite _ _ _).finiteAt_of_degree_bound 4
        (JetKernel.localize_value_eq_zero_of_four_lt _ _ _) κ ρ s
    let L := loc.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      hphase κ ρ s hκ.le hρ hs hloc
    let B := U.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      hphase κ ρ s hκ.le hρ hs hU
    let shift := L + trimmed - B
    let active := finiteVolumeAdaptedActiveModes D k
      (fun i => finiteVolumeBBFGridMomentum Γ τ (grid i))
    WitnessGridChartBalanced shift ∧
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection active) (read shift) = 0 := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro phase hphase read trimmed jscale loc hloc L B shift active
  let P := finiteVolumeActiveModeProjection active
  have hP (a : Fin 4) (χ : AddChar Q[Γ] ℂ)
      (ha : ¬ momentumNorm (D.A (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ))) ≤
        2 * infraredScale D.shell k) :
      P (finiteVolumeBBFGridField Γ grid a χ) = 0 := by
    let i := grid.symm (infraredLabelFlavor a, χ)
    have hi : i ∉ active := by
      intro hi
      exact ha (by simpa [active, finiteVolumeAdaptedActiveModes, i] using hi)
    dsimp only [finiteVolumeBBFGridField]
    split_ifs
    · rw [map_smul, show P (blackVector i) = 0 by
        simp [P, hi], smul_zero]
    · change P (whiteVector i) = 0
      simp [P, hi]
  let rem := sourceRGRemainder jscale U
  let raw := rem.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
    hphase κ ρ s hκ.le hρ hs hraw
  have hrawKernel : loc.add rem = U := by
    apply JetKernel.ext_value
    funext n a x
    simp only [loc, rem, sourceRGRemainder, JetKernel.add, JetKernel.smul, neg_one_mul]
    abel
  let chart (K : {K : JetKernel W.fermiPoint // K.FiniteAt κ ρ s}) :=
    K.val.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      hphase κ ρ s hκ.le hρ hs K.property
  have hadd : (loc.add rem).FiniteAt κ ρ s := hrawKernel.symm ▸ hU
  have hsum : B = L + raw := by
    calc
      B = chart ⟨loc.add rem, hadd⟩ := by
        change chart ⟨U, hU⟩ = chart ⟨loc.add rem, hadd⟩
        exact congrArg chart (Subtype.ext hrawKernel.symm)
      _ = L + raw := witnessLastMode_periodizedChart_add loc rem Γ
        (fun _ a i => phase (a i.succ).1) hphase κ ρ s hκ.le hρ hs hloc hraw hadd
  have hshift : shift = trimmed - raw := by
    dsimp only [shift]
    rw [hsum]
    abel
  rw [hshift]
  have htr := witnessGridChart_periodizedChart_balanced (V.trim D.shell k) Γ
    (fun _ a i => phase (a i.succ).1) hphase κ ρ s hκ.le hρ hs htrim
  have hra := witnessGridChart_periodizedChart_balanced (sourceRGRemainder (infraredScale D.shell k) U) Γ
    (fun _ a i => phase (a i.succ).1) hphase κ ρ s hκ.le hρ hs hraw
  refine ⟨?_, ?_⟩
  · intro n a ha x
    rw [lp.coeFn_sub, Pi.sub_apply, htr n a ha x, hra n a ha x, sub_zero]
  · let E := ExteriorAlgebra.map P
    have he := lastMode_periodizedChart_sampledTrim_eq_rawRemainder_on_active Γ D k W hp τ hτ
      grid P hP hball hR hκ hρ hs h hU hV hraw htrim
    change E (read trimmed) = E (read raw) at he
    have ha : read (trimmed - raw) + read raw = read trimmed := by
      rw [← finiteVolumeBBFGridChartPolynomial_add Γ W.fermiPoint τ grid κ ρ s,
        sub_add_cancel]
    have he' := congrArg E ha
    change E (read (trimmed - raw) + read raw) = E (read trimmed) at he'
    rw [map_add, he] at he'
    exact add_right_cancel (he'.trans (zero_add _).symm)

end TiltedIsing.Impl.Transfer
