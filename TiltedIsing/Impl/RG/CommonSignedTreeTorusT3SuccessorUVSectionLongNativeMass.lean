-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionPhysicalLongNativeAggregate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMassAssemblyNamedInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8PhysicalDatum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedFastLineCircle
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLongNativeRateCap
import Mathlib.Tactic

/-! # Transfer of the all-orders native carrier mass to the physical S-8 row -/

public section

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG.Weak51
  TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- A uniform absolute carrier mass for the all-orders row gives the consumer's finite-set mass
for the physical `longNative` component. The order shift is `k ↦ k + 1`; the row bridge accounts
for the root gauge and the `σ.symm 0` section-length cut. -/
theorem uvSectionS8LongNativeInput_of_uniform_carrierMass
    {Ξ : Type} [TopologicalSpace Ξ]
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b)
    (F : ℝ → RGAdmissible Ξ) (Data : ∀ β : ℝ, Type*)
    (datum : ∀ β, Data β → UVSectionS8PhysicalDatum (F β) P β)
    (κ ρ Cd cd a H budget : ℝ)
    (hρ : 0 < ρ) (hCd : 0 ≤ Cd)
    (hbudget : 0 ≤ budget)
    (hMass : ∀ᶠ β : ℝ in Filter.atTop, ∀ d : Data β,
      ∀ᶠ t in 𝓕,
        (∑' p : ℕ × FiniteVolumeJetIndex Γ[(datum β d).T],
          ENNReal.ofReal
            (finiteVolumeJetChartWeight Γ[(datum β d).T] κ ρ (s.val / 2) p.2 *
              ‖uvSectionS8PhysicalLongNativeRowAt (datum β d) t p.1 p.2‖)) ≤
          ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * H))) *
              Real.sqrt ((datum β d).T.scale * (s.val / 2))))) :
    LongNativeInput P (fun β d => (datum β d).T)
      (fun β d => uvSectionS8PhysicalRowsOfDatum (datum β d)) κ ρ Cd cd
      (a / (2 * Real.sqrt (24 * H))) budget := by
  dsimp only [LongNativeInput, Input, uvSectionS8MassAt, PhysicalT3UVSectionS8Mass]
  classical
  filter_upwards [hMass] with β hβ
  intro d I
  filter_upwards [hβ d] with t ht
  let rows := uvSectionS8PhysicalRowsOfDatum (datum β d)
  let f (p : ℕ × FiniteVolumeJetIndex Γ[(datum β d).T]) :=
    finiteVolumeJetChartWeight Γ[(datum β d).T] κ ρ (s.val / 2) p.2 *
      ‖uvSectionS8Component rows 1 t p.1 p.2‖
  let carrier (p : ℕ × FiniteVolumeJetIndex Γ[(datum β d).T]) :=
    ENNReal.ofReal (finiteVolumeJetChartWeight Γ[(datum β d).T] κ ρ (s.val / 2) p.2 *
      ‖uvSectionS8PhysicalLongNativeRowAt (datum β d) t p.1 p.2‖)
  let lift (p : ℕ × FiniteVolumeJetIndex Γ[(datum β d).T]) := (p.1 - 1, p.2)
  let Ipos := I.filter (fun p => p.1 ≠ 0)
  have hweight : ∀ p : ℕ × FiniteVolumeJetIndex Γ[(datum β d).T],
      0 < finiteVolumeJetChartWeight Γ[(datum β d).T] κ ρ (s.val / 2) p.2 := by
    intro p
    exact finiteVolumeJetChartWeight_pos _ κ ρ (s.val / 2) hρ (half_pos s.property) p.2
  have hrow (k : ℕ) (j : FiniteVolumeJetIndex Γ[(datum β d).T]) :
      rows.longNative t (k + 1) j = uvSectionS8PhysicalLongNativeRowAt (datum β d) t k j := by
    simpa only [rows, uvSectionS8PhysicalRowsOfDatum] using
      uvSectionS8PhysicalRowsAt_longNative_eq_historySum (datum β d) t k j
  have hterm : ∀ p, f p ≤
      finiteVolumeJetChartWeight Γ[(datum β d).T] κ ρ (s.val / 2) p.2 *
        ‖uvSectionS8PhysicalLongNativeRowAt (datum β d) t (p.1 - 1) p.2‖ := by
    intro p
    by_cases hk : p.1 = 0
    · simp [f, uvSectionS8Component, hk]
      exact mul_nonneg (le_of_lt (hweight p)) (norm_nonneg _)
    · obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have hp1 : p.1 = k + 1 := by omega
      have hcomponent :
          ‖uvSectionS8Component rows 1 t (k + 1) p.2‖ ≤
          ‖uvSectionS8PhysicalLongNativeRowAt (datum β d) t k p.2‖ := by
        by_cases heven : Even (p.2.1 + 2)
        · simp only [uvSectionS8Component, if_pos heven]
          change ‖uvSectionS8RawComponent rows 1 t (k + 1) p.2‖ ≤ _
          rw [show uvSectionS8RawComponent rows 1 t (k + 1) p.2 =
            rows.longNative t (k + 1) p.2 by rfl, hrow]
        · simp [uvSectionS8Component, heven]
      simpa [f, hp1, Nat.add_sub_cancel_right] using
        (mul_le_mul_of_nonneg_left hcomponent (le_of_lt (hweight (k + 1, p.2))))
  have htermENN (p : ℕ × FiniteVolumeJetIndex Γ[(datum β d).T]) :
      ENNReal.ofReal (f p) ≤ if p.1 = 0 then 0 else carrier (lift p) := by
    by_cases hk : p.1 = 0
    · simp [f, uvSectionS8Component, hk]
    · rw [if_neg hk]
      change ENNReal.ofReal (f p) ≤
        ENNReal.ofReal (finiteVolumeJetChartWeight Γ[(datum β d).T] κ ρ (s.val / 2) p.2 *
          ‖uvSectionS8PhysicalLongNativeRowAt (datum β d) t (p.1 - 1) p.2‖)
      exact ENNReal.ofReal_le_ofReal (hterm p)
  have hsumENN :
      ENNReal.ofReal (∑ p ∈ I, f p) ≤
        ∑ p ∈ I, if p.1 = 0 then 0 else carrier (lift p) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun p hp =>
      mul_nonneg (le_of_lt (hweight p)) (norm_nonneg _))]
    exact Finset.sum_le_sum fun p hp => htermENN p
  have hsumFilter :
      (∑ p ∈ I, if p.1 = 0 then 0 else carrier (lift p)) =
        ∑ p ∈ Ipos, carrier (lift p) := by
    calc
      _ = ∑ p ∈ I, if p.1 ≠ 0 then carrier (lift p) else 0 := by
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hk : p.1 = 0 <;> simp [hk]
      _ = ∑ p ∈ Ipos, carrier (lift p) := by
        rw [← Finset.sum_filter]
  have hinj : Set.InjOn lift (Ipos : Set (ℕ × FiniteVolumeJetIndex Γ[(datum β d).T])) := by
    intro p hp q hq hpq
    have hfirst := congrArg Prod.fst hpq
    have hsecond := congrArg Prod.snd hpq
    apply Prod.ext
    · have hp0 : p.1 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hq0 : q.1 ≠ 0 := (Finset.mem_filter.mp hq).2
      have hpEq : p.1 - 1 + 1 = p.1 := by omega
      have hqEq : q.1 - 1 + 1 = q.1 := by omega
      change p.1 - 1 = q.1 - 1 at hfirst
      rw [← hpEq, hfirst, hqEq]
    · exact hsecond
  have hsumImage :
      (∑ p ∈ Ipos, carrier (lift p)) = ∑ q ∈ Ipos.image lift, carrier q := by
    exact (Finset.sum_image hinj).symm
  have hsumTsum :
      (∑ q ∈ Ipos.image lift, carrier q) ≤ ∑' q, carrier q := ENNReal.sum_le_tsum _
  have hfinal : ENNReal.ofReal (∑ p ∈ I, f p) ≤
      ENNReal.ofReal (budget * coefficientRgMovingScale Cd cd β *
        Real.exp (-(a / (2 * Real.sqrt (24 * H))) *
          Real.sqrt ((datum β d).T.scale * (s.val / 2)))) := by
    calc
      _ ≤ ∑ p ∈ I, if p.1 = 0 then 0 else carrier (lift p) := hsumENN
      _ = ∑ p ∈ Ipos, carrier (lift p) := hsumFilter
      _ = ∑ q ∈ Ipos.image lift, carrier q := hsumImage
      _ ≤ ∑' q, carrier q := hsumTsum
      _ ≤ _ := by simpa [carrier] using ht
  have htarget : 0 ≤ budget * coefficientRgMovingScale Cd cd β *
      Real.exp (-(a / (2 * Real.sqrt (24 * H))) *
        Real.sqrt ((datum β d).T.scale * (s.val / 2))) := by
    unfold coefficientRgMovingScale
    positivity
  exact (ENNReal.ofReal_le_ofReal_iff htarget).mp (by simpa [f, rows] using hfinal)

/-- The selector's inverse reserve, section shell control, source norm, smallness and weighted
spatial summability discharge the all-orders fast-line premise on that same member. -/
theorem uvTaggedNativeFastSample_allOrdersFast_of_memberExports
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hO : S2PhysicalChart S.family S.member O) {M κline s₀ Ci Cg : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    (C : JetKernelTreeShellControl
      (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κline s₀ Ci Cg)
    (hscale : (sourceFastSetup S.family S.member).s0.val = s₀)
    (hpar : ‖(sourceFastSetup S.family S.member).y‖ ≤
      (sourceFastSetup S.family S.member).s0.val)
    (hsmall : 4 * (Ci * 4 ^ jetMaxOrder) *
      (sourceFastSetup S.family S.member).s0.val ≤ 1 / 2)
    (hb : Summable (fun x : ℤ × ℤ =>
      firstIntegrationSpatialWeight
        ((κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀ / 2)) x *
        ‖dressedSourceFastSpatialMatrixElement S.family S.member x‖))
    {a sc : ℝ} (hsc : sc = s₀ / 2)
    (hcap : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κline) :
    let Γ := torusFirstStepModePeriodLattice T
    let χs := AddChar (HexCoord ⧸ Γ) ℂ
    let symbol := uvTaggedNativeFastSample G S O 1
    let f (q : HexCoord ⧸ Γ) := (Fintype.card X[T] : ℂ)⁻¹ *
      ∑ χ : χs, symbol χ * χ (-q)
    let Lfast := firstStepPlanarWeightedNorm
        ((κline / Real.sqrt (Real.sqrt 2)) * Real.sqrt (s₀ / 2))
        (dressedSourceFastSpatialMatrixElement S.family S.member) +
      8 * ((Ci * 4 ^ jetMaxOrder) / (s₀ / 2))
    firstStepTorusWeightedNorm Γ (a * Real.sqrt sc) f ≤ Lfast := by
  intro Γ χs symbol f Lfast
  have hrate := uvLongNativeFastLineRate_le_of_selectorCap hsc hcap
  have hline := uvTaggedNativeFastSample_lineMass_uniform_on_disc G S O hO hM C
    hscale hpar hsmall hrate hb
  have hlineOne := hline 1 (by norm_num)
  simpa only [Γ, χs, symbol, f, Lfast] using hlineOne

/-- A positive selected section exponent admits the all-orders decay rate and chart exponent
simultaneously; the fast-line cap is imposed before the chart exponent is chosen. -/
theorem uvLongNativeRateChartExponents_of_sectionShell
    {κline H : ℝ} (hκline : 0 < κline) (hH : 0 < H) :
    ∃ a κchart : ℝ, 0 < a ∧ 0 < κchart ∧
      Real.rpow 2 (1 / 4 : ℝ) * a ≤ κline ∧
      κchart * Real.sqrt (48 * H ^ 2) ≤ a / 2 := by
  let q := Real.rpow 2 (1 / 4 : ℝ)
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hHroot : 0 < Real.sqrt (48 * H ^ 2) := by positivity
  let a := κline / (2 * q)
  let κchart := a / (2 * Real.sqrt (48 * H ^ 2))
  refine ⟨a, κchart, div_pos hκline (by positivity), div_pos (div_pos hκline (by positivity))
    (by positivity), ?_, ?_⟩
  · dsimp only [a]
    change q * (κline / (2 * q)) ≤ κline
    field_simp [hq.ne']
    linarith
  · dsimp [κchart]
    have hsqrt : Real.sqrt (48 * H ^ 2) ≠ 0 := hHroot.ne'
    calc
      (a / (2 * Real.sqrt (48 * H ^ 2))) * Real.sqrt (48 * H ^ 2) = a / 2 := by
        field_simp [hsqrt]
      _ ≤ a / 2 := le_rfl

end TiltedIsing.Impl.RG.Packet3
