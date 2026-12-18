-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8PhysicalDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowPinned
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeExceptionalBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongWindowMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionCarrierProfile
import Mathlib.Tactic

/-! # Bind the omission inputs to the physical section rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => Pt ⧸ Γ[T]

private theorem uvSectionKeep_project_not_inr
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (root : HexCoord) (p : TorusFirstTreesPlanarInput)
    (hkeep : UVSectionKeep D T root p)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (e : RGTorusEdgeOrbit T) :
    TorusFirstTreesPlanarInput.project T p hi ≠ Sum.inr e := by
  obtain ⟨A, hp, hsupport, hsize⟩ := hkeep
  subst p
  simp [TorusFirstTreesPlanarInput.project]

private theorem uvSectionEndpoint_pattern_small
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) (patch : Finset HexVertex)
    (p : UVNativeFieldEndpoint T) (hp : p ∈ uvSectionEndpoints D T root patch) :
    ∃ P : RGTorusPattern T, p = .inl P ∧
      (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ) := by
  obtain ⟨matchOwner, hproject, hsmall⟩ := uvSection_exists_matchOwner D T root patch
  let q : ↥(uvSectionEndpoints D T root patch) := ⟨p, hp⟩
  obtain ⟨A, hA, hsupport, hkeepSize⟩ := (matchOwner q).property
  obtain ⟨hi, hproj⟩ := hproject q
  have hsize := (hsmall q A hA).2
  have hkeep : UVSectionKeep D T root ((matchOwner q).val.val) :=
    ⟨A, hA, hsupport, hkeepSize⟩
  cases p with
  | inl P =>
      refine ⟨P, rfl, ?_⟩
      simpa [torusFirstTreesInputPattern] using hsize
  | inr e =>
      have hneq := uvSectionKeep_project_not_inr D (T := T) root
        ((matchOwner q).val.val) hkeep hi e.val
      have heq : TorusFirstTreesPlanarInput.project T (matchOwner q).val.val hi =
          Sum.inr e.val := by
        calc
          TorusFirstTreesPlanarInput.project T (matchOwner q).val.val hi =
              Sum.elim Sum.inl (Sum.inr ∘ Subtype.val) (Sum.inr e) := hproj.symm
          _ = Sum.inr e.val := rfl
      exact (hneq heq).elim

private theorem uvSectionEndpoint_history_has_no_largeOwner
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (root : HexCoord) (patch : Finset HexVertex)
    {k : ℕ} (h : UVNativeFieldHistory T k)
    (hmem : ∀ i, h.val.1 i ∈ uvSectionEndpoints D T root patch) :
    ¬ ∃ i : Fin (k+1), ∃ P : RGTorusPattern T,
      h.val.1 i = .inl P ∧ D.cstar * (T.scale : ℝ) ≤ (rgTorusPatternSize P : ℝ) := by
  rintro ⟨i, P, hi, hlarge⟩
  obtain ⟨P', hp', hsmall⟩ := uvSectionEndpoint_pattern_small D hT root patch
    (h.val.1 i) (hmem i)
  have hEq : P' = P := Sum.inl.inj (hp'.symm.trans hi)
  subst P'
  exact (not_le_of_gt hsmall) hlarge

private theorem uvSectionPhysical_retainedNoneRows_zero
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (t : Window) (k : ℕ)
    (j : FiniteVolumeJetIndex Γ[d.T]) :
    uvSectionS8PhysicalRowsAt d t (k+1) j 3 = 0 := by
  classical
  unfold uvSectionS8PhysicalRowsAt
  let patch := uvSectionS8WindowPatch t
  let H := UVNativeFieldHistory d.T k
  let histories : Finset H := Finset.univ.filter fun h =>
    ∀ v, h.val.1 v ∈ uvSectionEndpoints F d.T 0 patch
  let length (σ : Equiv.Perm (Fin (j.1+2))) (h : H) :=
    uvSectionFieldLength F d.hT 0 σ h
  have hNoLarge (h : H) (hh : h ∈ histories) :=
    uvSectionEndpoint_history_has_no_largeOwner F d.hT 0 patch h
      ((Finset.mem_filter.mp hh).2)
  have hlen (σ : Equiv.Perm (Fin (j.1+2))) (h : H) (hh : h ∈ histories) :
      length σ h ≠ none := by
    intro hnone
    have hlarge :=
      (PhysicalT3Successor.uvSectionExceptional_none_imp_largeOwner F d.hT 0 σ h hnone)
    exact hNoLarge h hh hlarge
  apply Finset.sum_eq_zero
  intro σ _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro h hh
  have hnotNone := hlen σ h hh
  have hnot : (length σ h).isNone = false := by
    cases hl : length σ h with
    | none => exact False.elim (hnotNone hl)
    | some L => rfl
  simp [length, hnot]

theorem physicalT3_uvSectionS8_exceptionalInput_zero
    {Ξ : Type} [TopologicalSpace Ξ] {F : ℝ → RGAdmissible Ξ}
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (Data : ∀ β : ℝ, Type*)
    (datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F β) P β)
    (κ ρ Cd cd rate : ℝ) :
    ExceptionalInput P (fun β d => (datum β d).T)
      (fun β d => uvSectionS8PhysicalRowsOfDatum (datum β d)) κ ρ Cd cd rate 0 := by
  apply Filter.Eventually.of_forall
  intro β d I
  apply Filter.Eventually.of_forall
  intro t
  have hzero : ∀ k j,
      uvSectionS8Component (uvSectionS8PhysicalRowsOfDatum (datum β d)) 3 t k j = 0 := by
    intro k j
    by_cases hk : k = 0
    · simp [uvSectionS8Component, hk]
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [uvSectionS8Component, ite_false]
      by_cases he : Even (j.1 + 2)
      · simp only [he, ite_true, uvSectionS8RawComponent]
        exact uvSectionPhysical_retainedNoneRows_zero (datum β d) t k' j
      · simp [he]
  simp [hzero]

/-- The pinned carrier-row estimate also bounds the physical absolute word mass on the
same small-pattern history. The degree guard and emitting-slot leg stay explicit. -/
theorem uvSectionNativeHistoryAbsolutePinnedMass_le_of_smallCarrier
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    {k n : ℕ} (j : PhysicalT3Successor.UVSmallTupleCarrier F T k) (i : Fin (n+2)) :
    uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i
        (PhysicalT3Successor.uvSmallTupleToField j) ≤
      if j.2.val.degree = n+2 then
        ENNReal.ofReal ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
          (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
          (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
          (PhysicalT3Successor.uvSmallTupleToField j).val Fin.elim0‖ *
          (ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r
            (j.2.val.emitter (PhysicalT3Successor.uvSlotOfDegree n i j)).2) *
            ENNReal.ofReal ((uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁) ^ (n+1)))
      else 0 := by
  classical
  have hsum : uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i
      (PhysicalT3Successor.uvSmallTupleToField j) =
      ∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        ‖uvNativeFieldHistoryRow F β ξ hT G S O ix cut r
          (PhysicalT3Successor.uvSmallTupleToField j)
          (fun l => (z l).1) (fun l => (z l).2)‖ₑ else 0 := by
    unfold uvSectionNativeHistoryAbsolutePinnedMass
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => by split_ifs <;> positivity)]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs
    · exact ofReal_norm _
    · simp
  rw [hsum]
  exact PhysicalT3Successor.uvNativeRow_pinned_enorm_le F β ξ hT G S O hR hC H hs1
    hk0 hk1 hq ix cut hr j n i

/-- The pinned-row estimate becomes the degree-weighted carrier mass after the explicit
`t^(n+2)` scaling. This records the degree-dependent `Abar^(n+1)` factor used by the chart sum. -/
theorem uvPinnedRowMass_mul_scale_le_of_externalBound
    {n : ℕ} (mass b leg : ℝ≥0∞) (ext t Abar : ℝ)
    (hMass : mass ≤ b * (leg * ENNReal.ofReal (ext^(n+1))))
    (hExt : 0 ≤ ext) (hA : ext ≤ Abar) :
    mass * ENNReal.ofReal (t^(n+2)) ≤
      (ENNReal.ofReal (t^(n+2)) * b * leg) * ENNReal.ofReal (Abar^(n+1)) := by
  have hpow : ENNReal.ofReal (ext^(n+1)) ≤ ENNReal.ofReal (Abar^(n+1)) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hExt hA (n+1))
  calc
    _ ≤ (b * (leg * ENNReal.ofReal (ext^(n+1)))) * ENNReal.ofReal (t^(n+2)) :=
      mul_le_mul' hMass le_rfl
    _ = (b * leg * ENNReal.ofReal (ext^(n+1))) * ENNReal.ofReal (t^(n+2)) := by ac_rfl
    _ ≤ (b * leg * ENNReal.ofReal (Abar^(n+1))) * ENNReal.ofReal (t^(n+2)) := by
      exact mul_le_mul' (mul_le_mul' le_rfl hpow) le_rfl
    _ = (ENNReal.ofReal (t^(n+2)) * b * leg) * ENNReal.ofReal (Abar^(n+1)) := by ac_rfl

/-- The finite-volume degree prefactor converts the row estimate's `Abar^(n+1)` correction to
the uniform `sc⁻² * Abar⁻¹` budget used by the all-orders chart profile. -/
theorem uvPinnedRowMass_mul_finiteVolumeScale_le_of_scaledBound
    {n : ℕ} (mass base : ℝ≥0∞) (ρ sc Abar t : ℝ)
    (hScaled : mass * ENNReal.ofReal (t^(n+2)) ≤
      base * ENNReal.ofReal (Abar^(n+1)))
    (hρ : 0 < ρ) (hsc : 0 < sc) (hAbar : 0 < Abar)
    (ht : t = ρ * Real.sqrt sc * Abar) :
    mass * ENNReal.ofReal
        (ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2 - 2)) ≤
      base * ENNReal.ofReal (sc⁻¹ ^ 2 * Abar⁻¹) := by
  let chartScale : ℝ := ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2 - 2)
  let budgetFactor : ℝ := sc⁻¹ ^ 2 * Abar⁻¹
  have hscPow : sc^(((n+2 : ℕ) : ℝ)/2 - 2) =
      (Real.sqrt sc)^(n+2) / sc^2 := by
    rw [Real.rpow_sub hsc (((n+2 : ℕ) : ℝ)/2) 2,
      Real.rpow_div_two_eq_sqrt ((n+2 : ℕ) : ℝ) hsc.le]
    rw [Real.rpow_natCast (Real.sqrt sc) (n+2)]
    exact congrArg (fun y : ℝ => (Real.sqrt sc)^(n+2) / y)
      (Real.rpow_natCast sc 2)
  have hscale : chartScale * Abar^(n+1) = budgetFactor * t^(n+2) := by
    rw [show chartScale = ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2 - 2) from rfl,
      show budgetFactor = sc⁻¹ ^ 2 * Abar⁻¹ from rfl, hscPow, ht]
    field_simp [hsc.ne', hAbar.ne']
    ring
  have htPow : 0 < t^(n+2) := by rw [ht]; positivity
  have hTzero : ENNReal.ofReal (t^(n+2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr htPow).ne'
  have hTtop : ENNReal.ofReal (t^(n+2)) ≠ ∞ := ENNReal.ofReal_ne_top
  have hDiv : mass ≤
      (base * ENNReal.ofReal (Abar^(n+1))) / ENNReal.ofReal (t^(n+2)) :=
    (ENNReal.le_div_iff_mul_le (Or.inl hTzero) (Or.inl hTtop)).2 hScaled
  have hratioReal :
      (Abar^(n+1) / t^(n+2)) * chartScale = budgetFactor := by
    calc
      _ = (chartScale * Abar^(n+1)) / t^(n+2) := by ring
      _ = (budgetFactor * t^(n+2)) / t^(n+2) := by rw [hscale]
      _ = budgetFactor := by field_simp [ne_of_gt htPow]
  have hratioBase : 0 ≤ Abar^(n+1) / t^(n+2) := by positivity
  have hratio :
      (ENNReal.ofReal (Abar^(n+1)) / ENNReal.ofReal (t^(n+2))) *
          ENNReal.ofReal chartScale = ENNReal.ofReal budgetFactor := by
    calc
      _ = ENNReal.ofReal ((Abar^(n+1) / t^(n+2)) * chartScale) := by
        rw [← ENNReal.ofReal_div_of_pos htPow, ← ENNReal.ofReal_mul hratioBase]
      _ = _ := by rw [hratioReal]
  calc
    _ ≤ ((base * ENNReal.ofReal (Abar^(n+1))) /
          ENNReal.ofReal (t^(n+2))) * ENNReal.ofReal chartScale :=
      mul_le_mul' hDiv le_rfl
    _ = base * ((ENNReal.ofReal (Abar^(n+1)) /
          ENNReal.ofReal (t^(n+2))) * ENNReal.ofReal chartScale) := by
      simp only [div_eq_mul_inv]
      ac_rfl
    _ = base * ENNReal.ofReal budgetFactor := by rw [hratio]

/-- On a matching degree, the physical pinned history mass times the `t^(n+2)` is bounded by
the exact small-tuple carrier mass, with the unavoidable `Abar^(n+1)` factor exposed. -/
theorem uvSectionNativeHistoryAbsolutePinnedMass_mul_scale_le_smallCarrierProfile
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    {k n : ℕ} (j : PhysicalT3Successor.UVSmallTupleCarrier F T k) (i : Fin (n+2))
    (t Abar : ℝ)
    (hA : uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar)
    (hdeg : j.2.val.degree = n+2) :
    uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i
        (PhysicalT3Successor.uvSmallTupleToField j) * ENNReal.ofReal (t^(n+2)) ≤
      uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O
        (fun q => PhysicalT3Successor.uvSlotOfDegree n i q.2) ⟨k,j⟩ *
        ENNReal.ofReal (Abar^(n+1)) := by
  have hMass := uvSectionNativeHistoryAbsolutePinnedMass_le_of_smallCarrier F β ξ hT G S O
    hR hC H hs1 hk0 hk1 hq ix cut hr j i
  rw [if_pos hdeg] at hMass
  have hκ₀ : 0 ≤ κ₀ := le_trans (norm_nonneg _) (hk0 0)
  have hκ₁ : 0 ≤ κ₁ := le_trans
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hk1 0)
  have hExt : 0 ≤ uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁ :=
    mul_nonneg (uvExternalL1_nonneg T cut G.twist)
      (uvReceivingColumnConst_nonneg H.line_pos H.scale_pos hκ₀ hκ₁ hq)
  let b : ℝ≥0∞ := ‖physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist
    (physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0)
    (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge))
    (uvSmallTupleToField j).val Fin.elim0‖ₑ
  let leg : ℝ≥0∞ := ENNReal.ofReal
    (uvPinnedLegNorm G S O ix cut r
      (j.2.val.emitter (uvSlotOfDegree n i j)).2)
  have hMass' : uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i
      (uvSmallTupleToField j) ≤ b * (leg * ENNReal.ofReal
        ((uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁) ^ (n+1))) := by
    simpa [b, leg, ofReal_norm] using hMass
  have hScaled := uvPinnedRowMass_mul_scale_le_of_externalBound
    (n := n) (mass := uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i
      (uvSmallTupleToField j)) (b := b) (leg := leg)
    (ext := uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁)
    (t := t) (Abar := Abar) hMass' hExt hA
  let carrier : Σ k : ℕ, UVSmallTupleCarrier F T k := ⟨k, j⟩
  have hpow : t ^ j.2.val.degree = t^(n+2) :=
    congrArg (fun d : ℕ => t^d) hdeg
  have hbase : uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O
      (fun q => uvSlotOfDegree n i q.2) carrier =
      ENNReal.ofReal (t^(n+2)) * b * leg := by
    simp only [uvSlottedLongCarrierBaseMass, carrier]
    rw [hpow]
    simp [uvSmallTupleToField, b, leg, ofReal_norm]
  change uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i
      (uvSmallTupleToField j) * ENNReal.ofReal (t^(n+2)) ≤
    uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O
      (fun q => uvSlotOfDegree n i q.2) carrier * ENNReal.ofReal (Abar^(n+1))
  rw [hbase]
  exact hScaled

/-- The chart scaling cancels the external one-step correction in the physical row
majorant, leaving exactly the uniform inverse-square and inverse-profile budget. -/
theorem uvSectionNativeHistoryAbsolutePinnedMass_mul_chartScale_le_smallCarrier
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    {k n : ℕ} (j : PhysicalT3Successor.UVSmallTupleCarrier F T k) (i : Fin (n+2))
    (ρ sc Abar t : ℝ) (hρ : 0 < ρ) (hsc : 0 < sc) (hAbar : 0 < Abar)
    (ht : t = ρ * Real.sqrt sc * Abar)
    (hA : uvExternalL1 T cut G.twist * uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar)
    (hdeg : j.2.val.degree = n+2) :
    uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i
        (PhysicalT3Successor.uvSmallTupleToField j) *
        ENNReal.ofReal (ρ^(n+2) * sc^(((n+2 : ℕ) : ℝ)/2 - 2)) ≤
      uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O
        (fun q => PhysicalT3Successor.uvSlotOfDegree n i q.2) ⟨k,j⟩ *
        ENNReal.ofReal (sc⁻¹ ^ 2 * Abar⁻¹) := by
  have hScaled := uvSectionNativeHistoryAbsolutePinnedMass_mul_scale_le_smallCarrierProfile
    F β ξ hT G S O hR hC H hs1 hk0 hk1 hq ix cut hr j i t Abar hA hdeg
  exact uvPinnedRowMass_mul_finiteVolumeScale_le_of_scaledBound
    (n := n)
    (mass := uvSectionNativeHistoryAbsolutePinnedMass F β ξ hT G S O ix cut r i
      (PhysicalT3Successor.uvSmallTupleToField j))
    (base := uvSlottedLongCarrierBaseMass β ξ hT G ix cut r t S O
      (fun q => PhysicalT3Successor.uvSlotOfDegree n i q.2) ⟨k,j⟩)
    (ρ := ρ) (sc := sc) (Abar := Abar) (t := t) hScaled hρ hsc hAbar ht

/-- Transfer a chart-scaled physical history reserve through an injective carrier map. The
factor `K` records the uniform correction left by the physical row estimate. -/
theorem uvAbsoluteHistoryChartProfile_le_of_scaledInjectiveCarrierMap
    {H D : Type} (P : H → Prop) (mass weight : H → ℝ≥0∞)
    (carrierMass : D → ℝ≥0∞) (carrier : {h : H // P h} → D)
    (hinj : Function.Injective carrier) (K B : ℝ≥0∞)
    (hRow : ∀ h : {h : H // P h},
      mass h.val * weight h.val ≤ K * carrierMass (carrier h))
    (hCarrier : (∑' d, carrierMass d) ≤ B) :
    (∑' h : H, if P h then mass h * weight h else 0) ≤ K * B := by
  have hScaledCarrier : (∑' d, K * carrierMass d) ≤ K * B := by
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul' le_rfl hCarrier
  exact uvAbsoluteHistoryProfile_le_of_injectiveCarrierMap P mass weight
    (fun d => K * carrierMass d) carrier hinj hRow hScaledCarrier

end TiltedIsing.Impl.RG.Packet3

