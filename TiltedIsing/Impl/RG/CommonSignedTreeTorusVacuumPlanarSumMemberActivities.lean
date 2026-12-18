-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberScale
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberOuter
import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # Compensated absolute activities at the supplied planar member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Dimers Lozenge Transfer Weak51
open scoped ENNReal

/-- Convert half the absolute input allowance to the ordinary outer tuple
norm at the supplied scale and spatial exponent. -/
@[expose] noncomputable def vacuumPlanarMemberOrdinaryBudget (s a δ : ℝ) : ℝ :=
  δ / (2 * ((s^2)⁻¹ * (16*(1+4/(a/2)^2+24/(a/2)^4))))

theorem vacuumPlanarMemberOrdinaryBudget_pos {s a δ : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hδ : 0 < δ) :
    0 < vacuumPlanarMemberOrdinaryBudget s a δ := by
  unfold vacuumPlanarMemberOrdinaryBudget
  positivity

/-- Pay the compensated correction and native activity budgets with the
absolute outer bounds on the same member and the same enumeration. The
outer allowance is chosen before temperature as a function of scale and
spatial exponent. -/
theorem vacuumPlanar_memberActivitiesAt_of_caps
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {C : FirstStepFamilyConstants} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F z O)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (ε : ConditionalRGDegreeParameter) (a : {x : ℝ // 0 < x})
    {κShell ρ δ Ci Cg Cp Ci' Cg' Cp' : ℝ}
    (hκShell : 0 < κShell) (hρ : 0 < ρ) (hδ : 0 < δ) (hCp' : 0 ≤ Cp')
    (hCaps : VacuumPlanarMemberScaleCaps ε F.s₀.val F.bStar ρ δ Ci Cg Ci' Cg' Cp')
    (hShell : VacuumPlanarSelectedShellBudgets O κShell Ci Cg Cp Ci' Cg' Cp')
    (ρm : NNReal) (B : ℝ≥0∞) (Rsrc : ℝ) (hρm : 0 < ρm) (hB : B < ⊤) :
    let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
    let κ := min κShell (a.val/8)
    let dOrd := vacuumPlanarMemberOrdinaryBudget F.s₀.val a.val δ
    (∀ n (root : Fin (2*n)),
      (∑' j : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
        firstTreeMarkedPolynomialNorm (firstStepFamilyCanonicalSourceSeriesTerm Q L M K z
          1 c.val (firstTreeWindowSite sites n) j) (firstTreeWindowOutput sites n) a.val root) ≤
            ENNReal.ofReal dOrd) →
    firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple Q K L M sites z)
      a c ρm ≤ B →
    (∀ J, MovingFirstStepSourceDoubleSummable Q K L M sites z Rsrc J) →
    ∀ (T : RGTorusShape) (H lo : ℝ), 0 < H → 0 < lo → rgTorusShapeNorm T ≤ H →
      lo ≤ (T.scale : ℝ) * (infraredScale O.shell 0/2) → ∀ e : CoefficientRgEdge,
      VacuumPlanarSelectedActivitiesAt Q K L M sites z O a c κ ρ ρm B Rsrc dOrd δ T e := by
  intro c κ dOrd hOrd hMarked hsum T H lo hH hlo hshape hsize e
  have hOrdPos : 0 < dOrd := vacuumPlanarMemberOrdinaryBudget_pos F.s₀.property a.property hδ
  have hκ : 0 < κ := lt_min hκShell (by positivity [a.property])
  let k : {x : ℝ // 0 < x} := ⟨κ, hκ⟩
  have hle : κ ≤ κShell := min_le_left _ _
  have hs : O.shell.dStar.val = F.s₀.val := congrArg Subtype.val hO.1
  have hs₁ : O.shell.dStar.val ≤ 1 := hs.symm ▸ hCaps.scale
  have hbox : ‖z.val‖ ≤ O.shell.dStar.val := by
    rw [hs]
    exact (vacuumPlanar_memberParameter_norm_le z.val).trans
      (z.property.trans (mul_le_of_le_one_left F.s₀.property.le hCaps.parameter))
  have hp : ∀ u v, u ≠ v → 2 * (movingNativeScale O.shell.dStar).val <
      momentumTorusDistance (O.shell.p u) (O.shell.p v) := by
    have h : 2 * (movingNativeScale O.shell.dStar).val ≤ 8 * O.shell.dStar.val := by
      change 2 * (O.shell.dStar.val/2) ≤ _
      linarith only [O.shell.dStar.property]
    intro u v huv
    fin_cases u <;> fin_cases v
    · exact (huv rfl).elim
    · exact h.trans_lt O.shell.zero_separation
    · rw [momentumTorusDistance_comm]
      exact h.trans_lt O.shell.zero_separation
    · exact (huv rfl).elim
  let η := a.val / 2
  have hη : 0 < η := by positivity [a.property]
  have hspace : 2 * κ * Real.sqrt O.shell.dStar.val + η ≤ a.val := by
    have hrt : Real.sqrt O.shell.dStar.val ≤ 1 := by simpa using Real.sqrt_le_sqrt hs₁
    have hk : κ ≤ a.val/8 := min_le_right _ _
    have hmul := (mul_le_of_le_one_right hκ.le hrt).trans hk
    rw [mul_assoc]
    dsimp only [η]
    linarith only [hmul, a.property]
  have hcomp : (O.shell.dStar.val^2)⁻¹ * (16*(1+4/η^2+24/η^4)) * dOrd +
      (6 * ρ^2 + ρ^4) * O.shell.dStar.val ≤ δ := by
    rw [hs]
    let A := (F.s₀.val^2)⁻¹ * (16*(1+4/η^2+24/η^4))
    have hA : 0 < A := by dsimp [A]; positivity [F.s₀.property]
    have he : A * dOrd = δ/2 := by
      change A * (δ / (2*A)) = δ/2
      field_simp [hA.ne']
    change A * dOrd + (6 * ρ^2 + ρ^4) * F.s₀.val ≤ δ
    rw [he]
    linarith only [hCaps.compensator]
  obtain ⟨⟨Gc⟩, ⟨Gn⟩, hc, hn⟩ := hShell
  have hweight (s : ℝ) (x : Pt) :
      jetKernelOneStepLineWeight κ s x ≤ jetKernelOneStepLineWeight κShell s x :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
  let N := movingNativeChart O
  let g := sourceRGShellPairing N (adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0)
  have hc' (l m : JetLeg × Pt) :
      ‖gc.value l m‖ * jetKernelOneStepLineWeight κ (infraredScale O.shell 0) (l.2-m.2) ≤
        Cp * infraredScale O.shell 0 ^ (1+(l.1.2.order+m.1.2.order)) :=
    (mul_le_mul_of_nonneg_left (hweight _ _) (norm_nonneg _)).trans (hc l m)
  have hn' (l m : JetLeg × Pt) :
      ‖g.value l m‖ * jetKernelOneStepLineWeight κ (infraredScale O.shell 0/2) (l.2-m.2) ≤
        Cp' * (infraredScale O.shell 0/2) ^ (1+(l.1.2.order+m.1.2.order)) :=
    (mul_le_mul_of_nonneg_left (hweight _ _) (norm_nonneg _)).trans (hn l m)
  obtain ⟨hgram, hτ, hτ', hr, hsmall⟩ := hCaps.activities
  have hcdeg : 4 / ε.val ≤ c.val :=
    div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hρdeg : ρ * Real.sqrt O.shell.dStar.val ≤ ε.val⁻¹ := by rw [hs]; exact hCaps.degree
  have hr' : 2 * ρ * Real.sqrt O.shell.dStar.val / min 1 c.val < 1 := by rw [hs]; exact hr
  obtain ⟨hE, hEnv, hSector, hMass⟩ := vacuumPlanar_expandedActivityMass_of_selectedReserves
    Q K L M sites z O ε a c k ρ ρm B hρm hB hMarked hp η dOrd δ hη hOrdPos.le hOrd hs₁
      hρ hspace hcdeg hρdeg hbox hcomp (Gc.shrinkSpatialExponent hκ.le hle) hc' g
      (Gn.shrinkSpatialExponent hκ.le hle) hn' hCp' hgram hτ hτ' hr' hsmall
  have hSigned := movingFirstStepSignedKernel_anchoredNorm_le_of_marked
    Q L M K z sites a c (ENNReal.ofReal dOrd) ENNReal.ofReal_ne_top hOrd
  exact ⟨hOrd, hMarked, hsum, (hSigned.trans_lt ENNReal.ofReal_lt_top).ne,
    hp, hE, hEnv, hSector, hMass T H lo hH hlo hshape hsize e⟩

end TiltedIsing.Impl.RG.Packet3

