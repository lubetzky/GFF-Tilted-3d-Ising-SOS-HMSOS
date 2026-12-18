-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellDifferenceBudget
public import TiltedIsing.Impl.Reference.PositionShellConnectedMass
public import TiltedIsing.Impl.Reference.PositionTorusCarryBudget
public import TiltedIsing.Impl.Reference.PositionTorusUnaryBudget
public import TiltedIsing.Impl.Reference.PositionTorusConnectedSeries
public import TiltedIsing.Impl.Reference.PositionContactCoefficients
import Mathlib.Tactic

/-! # Finite outgoing mass of the complete torus shell

The signed difference budget of the torus shell
(`selectedPositionTorusShellDifference_le_of_activity_and_degreeReserves`)
compares two inputs. Here the same component estimates are applied to a
single input: the carry, proper unary and connected parts of the
outgoing rows are bounded by the incoming mass, the incoming prices and
the small ordinary activity, and the contact part is a finite list of
atoms. Hence the outgoing rows have finite mass in both sectors
(`selectedPositionTorusShellRows_mass_lt_top_of_activity`). -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The carry part of the actual torus shell on one input is bounded by
the incoming sector mass. -/
theorem nativePositionShellRowsT_carry_mass_le_of_divisorGuard
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L κ ρ : ℝ)
    [Fact (0 < (packet7InitialRadius D/2)*L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹*((packet7InitialRadius D/2)*L))]
    [Fact (0 < (((2 : ℝ)^j)⁻¹/2)*((packet7InitialRadius D/2)*L))]
    (U : NativePositionWords labels) (a : ∀ m, C m → ℂ) (m : Fin 2) :
    let R := ((2 : ℝ)^j)⁻¹
    let T := (packet7InitialRadius D/2)*L
    let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
    0 < κ → 0 ≤ ρ → ‖ζ⁻¹ * d‖ ≤ 2 →
    (∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U m i).variation) < ⊤) →
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsT labels contacts D g j L U a
    let mass (l : NativePositionShellLabel labels (C := C) m) :=
      nativeJetMass T κ ρ (R/2) (R/2) (new.directions m l) (rows m l)
    (∑' i : I m, ∑' b, mass (.carry i b)) ≤
      32 * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
        nativeJetFamilyMass (labels.degree m) T κ ρ R R (labels.directions m) (U m) := by
  intro R T d ζ hκ hρ hDiv hU new rows mass
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hFin (i : I m) : IsFiniteMeasure (U m i).variation := by
    let _ : Nonempty (Fin (labels.degree m i) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m i⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T) κ hκ.le _).trans_lt
      (hU i)
  have h := nativePositionTorusCarry_trimmedMass_le
    (fun i => nativePositionCarryTrim labels i) (labels.positive m) (labels.even m)
    T κ ρ R hκ hρ hR d ζ hDiv (U m) hFin
  dsimp only [nativeJetFamilyMass] at h ⊢
  rw [ENNReal.tsum_sigma'] at h
  exact h

/-- The proper unary part of the actual torus shell on one input is
bounded by the incoming sector in the effective degree weight. -/
theorem nativePositionShellRowsT_unary_mass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ Γ κ₀ : ℝ, 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        (κ : ℝ), 0 < κ → κ ≤ κ₀ →
      ∀ {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
        (contacts : NativePositionWordLabels C) (m : Fin 2)
        (U : NativePositionWords labels) (a : ∀ n, C n → ℂ)
        (ρ A : ℝ), 0 ≤ ρ → 0 < A →
      let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
      ρ * Real.sqrt (‖ζ⁻¹‖/2) + A/4 ≤ A → Γ ≤ (A/4)^2 →
      (∀ l k, (labels.directions m l k).length ≤ 2) →
      (∀ l, (∫⁻ y, referenceUV_torusSteinerWeight (R*T L) κ (fun k => R • y k)
        ∂(U m l).variation) < ⊤) →
      let new := nativePositionShellWordLabels labels contacts
      let rows := nativePositionShellRowsT labels contacts D g j L U a
      let mass (l : NativePositionShellLabel labels (C := C) m) :=
        nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions m l) (rows m l)
      (∑' p : NativePositionShellTuple I m 0,
        ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)) ≤
        ENNReal.ofReal (512*Γ/A^2 * nativePositionTorusTrimCost κ) *
          nativeJetFamilyMass (labels.degree m) (T L) κ A R R (labels.directions m)
            (fun l => d^(labels.degree m l/2) • U m l) := by
  classical
  obtain ⟨Γ, κ₀, hΓ, hκ₀, hUnary⟩ := selectedPositionTorusProperUnary_trimmedMass_of_inputMass P
  refine ⟨Γ, κ₀, hΓ, hκ₀, ?_⟩
  intro i g j D R T hz L hL _ _ _ κ hκ hcap I C labels contacts m U a ρ A hρ hA
    d ζ hReserve hGram hDirs hU new rows mass
  let rooted := nativePositionRootedTupleEquiv (I := I) m 0
  rw [← rooted.tsum_eq
    (fun p => ∑' l : NativePositionWickBranch labels m p, mass (.wick 0 p l.1.val l.1.property l.2)),
    ENNReal.tsum_prod', nativeJetFamilyMass, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let tail : Fin 0 → I 0 := Fin.elim0
  rw [tsum_eq_single tail (fun q hq => (hq (funext fun k => k.elim0)).elim)]
  let p : NativePositionShellTuple I m 0 := rooted (l, tail)
  have hSlot (k : Fin 1) : k = 0 := Subsingleton.elim _ _
  have hFinite : IsFiniteMeasure (U m l).variation := by
    let _ : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) := ⟨.inl ⟨0, labels.positive m l⟩⟩
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le (R*T L) κ hκ.le _).trans_lt
      (hU l)
  have hRow := hUnary i g j hz hL κ hκ hcap (labels.even m l)
    (nativePositionSourceDegree_le m) (labels.colors m l) (labels.directions m l)
    (hDirs l) (U m l) d ζ ρ A hρ hA hReserve hGram
  let Input := Σ f : ℕ, Σ src : ℕ,
    (Fin f → Bool × Bool) × (Fin f → List (Fin 2)) ×
    VectorMeasure ((Fin f ⊕ Fin src) → ℝ × ℝ) ℂ × ℂ
  let packed (k : Fin 1) : Input :=
    let n := nativePositionTupleSector m k
    ⟨labels.degree n (p k), n.val, labels.colors n (p k), labels.directions n (p k),
      U n (p k), if n = 0 then 1 else (nativeDivisor D g j)⁻¹⟩
  let single : Input :=
    ⟨labels.degree m l, m.val, labels.colors m l, labels.directions m l, U m l, d⟩
  have hPacked : packed = fun _ => single := by
    funext k
    rw [hSlot k]
    rfl
  let geom := nativePositionShellGeometryT D g j L
  let trimGeom := nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _))
  let priced (w : Fin 1 → Input) : ℝ≥0∞ :=
    let f k := (w k).1
    let src k := (w k).2.1
    let β k := (w k).2.2.1
    let dirs k := (w k).2.2.2.1
    let X k := (w k).2.2.2.2.1
    let scale k := (w k).2.2.2.2.2
    if h : src 0 ≤ 1 then
      let keep (k : Fin (src 0)) : Σ i, Fin (src i) := ⟨0,k⟩
      let trim (K : {K : NativePositionRetainedSubset f β // 0 < K.pairs}) := K.val.trim dirs h
      let row (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin (src k)) → ℝ × ℝ) ℂ)
          (l : NativePositionTrimFamilyLabel trim) :=
        l.1.val.trimmedCoefficient geom trimGeom 0 dirs keep h U scale 1 ζ l.2
      nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => l.1.val.degree)
        (T L) κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2) (row X)
    else 0
  have hOne : priced (fun _ => single) ≤
      ENNReal.ofReal (512*Γ/A^2 * nativePositionTorusTrimCost κ) *
        nativeJetMass (T L) κ A R R (labels.directions m l)
          (d^(labels.degree m l/2) • U m l) := by
    simpa only [priced, single, dite_eq_left (nativePositionSourceDegree_le m), nativeJetMass] using hRow
  have hUntrimmed : priced packed = ∑' k : NativePositionWickBranch labels m p,
      mass (.wick 0 p k.1.val k.1.property k.2) := by
    have hFactor : (if m = 0 then ((0+1 : ℕ) : ℂ)⁻¹ else 1) = 1 := by simp
    have hRoot : (nativePositionTupleSector (r := 0) m 0).val ≤ 1 :=
      nativePositionSourceDegree_le m
    simp only [priced, packed, dite_eq_left hRoot, nativeJetFamilyMass,
      mass, new, rows, nativePositionShellRowsT, nativePositionShellCoefficients,
      nativePositionShellWordLabels, hFactor]
    rfl
  exact hUntrimmed.symm.le.trans ((congrArg priced hPacked).le.trans hOne)

/-- **Finite outgoing mass of the complete torus shell.** There are step
constants such that, under the divisor and degree-reserve guards of the
difference budget, every input with finite spatial moments, finite
sector masses, finite prices and small ordinary activity has outgoing
rows (with the signed Taylor and kinetic contacts) of finite mass in
both sectors. -/
theorem selectedPositionTorusShellRows_mass_lt_top_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      let T (L : ℝ) := (packet7InitialRadius D / 2) * L
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ (κ ρ A A₀ A₁ : ℝ), 0 < κ → κ ≤ κ₀ → 0 < ρ → 0 < A → 0 < A₀ → 0 < A₁ →
      let d (m : Fin 2) := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
      let ζ (m : Fin 2) := if m = 0 then nativeDivisor D g (j+1) else (1 : ℂ)
      let Au (m : Fin 2) := if m = 0 then A₀ else A₁
      (∀ m, ‖(ζ m)⁻¹ * d m‖ ≤ 2 ∧ ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + 4*Real.sqrt Γ ≤ A ∧
        Au m * Real.sqrt ‖d m‖ ≤ ρ ∧
        ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + Au m/4 ≤ Au m ∧ Γ ≤ (Au m/4)^2) →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)]
        {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ m l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (R • x) ∂(U m l).variation) < ⊤) →
      (∀ m, nativeJetFamilyMass (labels.degree m) (T L) κ ρ R R (labels.directions m) (U m) < ⊤) →
      let price (m : Fin 2) (l : I m) :=
        nativeJetMass (T L) κ A R R (labels.directions m l) (d m ^ (labels.degree m l/2) • U m l)
      (∀ m, (∑' l, price m l) < ⊤) → ENNReal.ofReal θ * (∑' l, price 0 l) ≤ 1/2 →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      ∀ m, nativeJetFamilyMass (new.degree m) (T L) κ ρ (R/2) (R/2) (new.directions m)
        (nativePositionShellRowsT_withContacts labels D g j L U m) < ⊤ := by
  obtain ⟨Γu, κu, hΓu, hκu, hUnary⟩ := nativePositionShellRowsT_unary_mass_le P
  obtain ⟨θc, Γc, κc, hθc, hΓc, hκc, hConn⟩ := selectedPositionTorusConnectedSeries_mass_of_activity P
  refine ⟨θc, max Γu Γc, min κu κc, hθc, hΓu.trans (le_max_left _ _), lt_min hκu hκc, ?_⟩
  intro i g j D R T hz κ ρ A A₀ A₁ hκ hκcap hρ hA hA₀ hA₁ d ζ Au hGuards L hL _ _ _ I labels U
    hDirs hU hMass price hE hSmall new m
  obtain ⟨hDiv, hTree, hCharge, hReserveU, hGramU⟩ := hGuards m
  have hAu : 0 < Au m := by dsimp [Au]; split <;> assumption
  have hTreeC : ρ * Real.sqrt (‖(ζ m)⁻¹‖/2) + 4*Real.sqrt Γc ≤ A :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right Γu Γc))
      (by norm_num : (0 : ℝ) ≤ 4))).trans hTree
  let kinetic := nativePositionKineticContacts D g (j+1)
  let amp (n : Fin 2) (l : NativePositionLocalLabel n) :=
    nativePositionShellTaylorContacts labels (nativePositionShellGeometryT D g j L)
      (nativePositionTrimGeometryT (T L) R (inv_pos.mpr (pow_pos zero_lt_two _)))
      (nativeDivisor D g j) (nativeDivisor D g (j+1)) U n l - kinetic n l
  have hCarry := nativePositionShellRowsT_carry_mass_le_of_divisorGuard labels
    nativePositionLocalWordLabels D g j L κ ρ U amp m hκ hρ.le hDiv (hU m)
  have hUn := hUnary i g j hz hL κ hκ (hκcap.trans (min_le_left _ _)) labels
    nativePositionLocalWordLabels m U amp ρ (Au m) hρ.le hAu hReserveU
    ((le_max_left Γu Γc).trans hGramU) (hDirs m) (hU m)
  have hPriceU := nativePosition_scaledInputFamilyMass_le_of_degreeReserve (labels.degree m)
    (labels.even m) (labels.directions m) (T L) κ R (Au m) ρ hAu.le (d m) hCharge (U m)
  have hCo := hConn i g j hz hL κ hκ (hκcap.trans (min_le_right _ _)) labels U hDirs m ρ A hρ.le
    hTreeC hU hSmall
  have hConnRows := nativePositionShellRowsT_connected_mass_le labels
    nativePositionLocalWordLabels D g j L κ ρ U amp m
  have hTrim : (32 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) < ⊤ := by finiteness
  have hUnC : ENNReal.ofReal (512*Γu/(Au m)^2 * nativePositionTorusTrimCost κ) < ⊤ :=
    ENNReal.ofReal_lt_top
  have hCoC : (64 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
      ENNReal.ofReal θc < ⊤ := by finiteness
  exact nativePositionShellRowsT_mass_lt_top_of_componentBudgets labels
    nativePositionLocalWordLabels D g j L κ ρ U amp m
    (hCarry.trans_lt (ENNReal.mul_lt_top hTrim (hMass m)))
    (hUn.trans_lt (ENNReal.mul_lt_top hUnC (hPriceU.trans_lt (hMass m))))
    (hCo.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top hCoC (hE m)) (hE 0)))

end TiltedIsing.Impl.Reference.Packet7R1
