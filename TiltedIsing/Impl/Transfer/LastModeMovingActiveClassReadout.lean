-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingChartTrim
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeSymbols
import all TiltedIsing.Impl.Transfer.LastModeMovingChartTrim
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation
import TiltedIsing.Impl.RG.CriticalFlowF54ClassStep
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import Mathlib.Tactic

/-! # Periodized readouts of the physical active-field action classes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Periodization and grid evaluation read a bulk action in precisely
its finite active-field class. Each inactive exterior word vanishes
after the common projection, and on a surviving word the quotient
symbol is the planar symbol with its physical twist (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_periodizedChart_eq_activeModePolynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (hP : ∀ (a : Fin 4) (χ : AddChar Q[Γ] ℂ),
      ¬ momentumNorm (D.A (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ))) ≤
        2 * infraredScale D.shell k →
      P (finiteVolumeBBFGridField Γ grid a χ) = 0)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (K : JetKernel D.shell.p) (hK : K.FiniteAt κ ρ s) :
    let phase (a : Fin 4) : AddChar Γ ℂ :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹ else
        τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    let U := K.periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      (fun _ a i γ => by
        dsimp only [phase, AddChar.compAddMonoidHom_apply]
        split_ifs
        · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
        · exact hτ _ _)
      κ ρ s hκ hρ hs hK
    let M := Fin 4 × AddChar Q[Γ] ℂ
    let q (m : M) := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor m.1, m.2)
    let S := {m : M // momentumNorm (D.A (q m)) ≤ 2 * infraredScale D.shell k}
    let ψ (m : S) := P (finiteVolumeBBFGridField Γ grid m.val.1 m.val.2)
    let weight (n : ℕ) := (Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ)
    ExteriorAlgebra.map P (finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s U) =
      jetFiniteModePolynomial (fun m : S => m.val.1) (fun m : S => q m.val) ψ weight K := by
  intro phase U M q S ψ weight
  let α (m : M) := m.1
  let v (m : M) := P (finiteVolumeBBFGridField Γ grid m.1 m.2)
  let active (m : M) := momentumNorm (D.A (q m)) ≤ 2 * infraredScale D.shell k
  let rows (n : ℕ) (a : Fin (n + 2) → JetLeg) :=
    K.periodizedRelativeRow Γ (n + 1) a (fun i => phase (a i.succ).1)
  have hrow : finiteVolumeJetChartDecode Γ κ ρ s U = rows :=
    (K.periodizedChart_norm_le Γ _ _ κ ρ s hκ hρ hs hK).1
  have hchar (m : S) :
      (finiteVolumeJetChargeCharacter m.val.1 (q m.val)).compAddMonoidHom Γ.subtype =
        phase m.val.1 := by
    ext γ
    have h := finiteVolumeJetChargeCharacter_grid_period Γ (τ (infraredLabelFlavor m.val.1))
      (hτ _) m.val.2 m.val.1 γ
    dsimp only [phase, AddChar.compAddMonoidHom_apply]
    split_ifs with ha
    · rw [AddChar.inv_apply']
      exact h.trans (ite_eq_left ha)
    · exact h.trans (ite_eq_right ha)
  rw [← K.periodizedRelativeRow_polynomial_eq Γ (fun m : S => m.val.1)
    (fun m : S => q m.val) ψ weight phase hchar hκ hρ hs hK]
  unfold finiteVolumeBBFGridChartPolynomial
  rw [hrow]
  simp only [finiteVolumeJetRowPolynomial, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  let f (a : Fin (n + 2) → M) :=
    if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p (α ∘ a) (q ∘ a) i)
    then weight n * finiteVolumeJetRowSymbol Γ rows n (α ∘ a) (q ∘ a)
    else 0
  have hF := lastMode_gridWordSum_restrict active v (fun m => hP m.1 m.2) f
  convert hF using 1
  · apply Finset.sum_congr rfl
    intro a _
    dsimp only [f, α, q, v, weight]
    split_ifs
    · rw [map_smul, ExteriorAlgebra.map_apply_ιMulti]
      rfl
    · rw [map_zero, zero_smul]
  · apply Finset.sum_congr rfl
    intro a _
    let b : Fin (n + 2) → M := Subtype.val ∘ a
    let c := InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p (α ∘ b) (q ∘ b) i)
    let z := weight n * finiteVolumeJetRowSymbol Γ rows n (α ∘ b) (q ∘ b)
    let Y := ExteriorAlgebra.ιMulti ℂ (n + 2) (v ∘ b)
    change (if c then z • Y else 0) = (if c then z else 0) • Y
    split_ifs <;> simp only [zero_smul]

/-- A sampled or trimmed representative of the same bulk action gives
the same active polynomial after periodization. The norm can be taken
on the representative chosen for the estimates. -/
theorem lastMode_periodizedChart_activeReadout_eq_of_actionClass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (hP : ∀ (a : Fin 4) (χ : AddChar Q[Γ] ℂ),
      ¬ momentumNorm (D.A (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ))) ≤
        2 * infraredScale D.shell k →
      P (finiteVolumeBBFGridField Γ grid a χ) = 0)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {K L : JetKernel D.shell.p} (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hclass : (sourceRGActionSetoid D k).r K L) :
    let phase (a : Fin 4) : AddChar Γ ℂ :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹ else
        τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    let hp (n : ℕ) (a : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (γ : Γ) :
        ‖phase (a i.succ).1 γ‖ = 1 := by
      dsimp only [phase, AddChar.compAddMonoidHom_apply]
      split_ifs
      · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
      · exact hτ _ _
    let read := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ ρ s
    ExteriorAlgebra.map P (read (K.periodizedChart Γ (fun _ a i => phase (a i.succ).1) hp κ ρ s
      hκ hρ hs hK)) =
      ExteriorAlgebra.map P (read (L.periodizedChart Γ (fun _ a i => phase (a i.succ).1) hp κ ρ s
        hκ hρ hs hL)) := by
  intro phase hp read
  rw [lastMode_periodizedChart_eq_activeModePolynomial Γ D k τ hτ grid P hP hκ hρ hs K hK,
    lastMode_periodizedChart_eq_activeModePolynomial Γ D k τ hτ grid P hP hκ hρ hs L hL]
  exact jetFiniteModePolynomial_congr D k _ _ _ _ (fun m => m.property) hclass

set_option backward.isDefEq.respectTransparency false in
/-- The periodized trim of a sampled integration agrees with the
exact raw subtraction on the actual active fields. Only finiteness is
needed for the raw remainder. The sampled chart is the one whose norm
is used in the finite-size comparison (§5.4.1 [`sec:infrared-scales`]). -/
theorem lastMode_periodizedChart_sampledTrim_eq_rawRemainder_on_active
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (k : ℕ)
    (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = D.shell.p)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (hP : ∀ (a : Fin 4) (χ : AddChar Q[Γ] ℂ),
      ¬ momentumNorm (D.A (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ))) ≤
        2 * infraredScale D.shell k →
      P (finiteVolumeBBFGridField Γ grid a χ) = 0)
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
    let raw := (sourceRGRemainder (infraredScale D.shell k) U).periodizedChart Γ
      (fun _ a i => phase (a i.succ).1) hphase κ ρ s hκ.le hρ hs hraw
    ExteriorAlgebra.map P (read trimmed) = ExteriorAlgebra.map P (read raw) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro phase hphase read trimmed raw
  have hsmall : W.radius < Real.pi / 2 := by
    linarith [(jetEnlargedSamplingRadius_valid_of_adaptedCutoff D k).2]
  have hlow := criticalF54_sampled_trim_represents_raw_remainder D k W
    hκ hρ hs hR h hU hV
  have hsymbol := hlow.symbolEquivalent_of_finiteAt W hsmall htrim hraw hκ.le hρ hs
  cases W
  dsimp only at hp
  cases hp
  apply lastMode_periodizedChart_activeReadout_eq_of_actionClass Γ D k τ hτ grid P hP
    hκ.le hρ hs htrim hraw
  intro n a q hq
  exact hsymbol n a q ⟨fun i => hball (q i) (hq.1 i), hq.2⟩

end TiltedIsing.Impl.Transfer
