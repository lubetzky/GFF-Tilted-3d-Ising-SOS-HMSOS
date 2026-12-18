-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
public import TiltedIsing.Impl.Reference.PositionPlaneContactMass
public import TiltedIsing.Impl.Reference.PositionTorusTrack
import Mathlib.Tactic

/-! # The plane track and the uniform size of its ordinary remainder

The plane track is the iterate of the plane shell with the prescribed
local contacts, carried by the same iterated word labels as the native
torus track. Its ordinary sector splits into the irrelevant remainder
and the relevant labels, which after the first step are the prescribed
quartic contact only. Under the run guards (step ratio, inverse field
normalization) and the prefix guard on the running quartic, the
remainder stays below `A‖g‖` at every depth, on one disc `‖g‖ < δ`
chosen before the chart, the coupling, the initial depth and the seed.
The contraction rate is `3/5 + 1/4 = 17/20`. -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The plane track from a seed at physical depth `j₀`: the iterate of the
plane shell, with the prescribed contacts at the outgoing depth. -/
@[expose] noncomputable def nativePositionPlaneTrack
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
    (seed : NativePositionWords base.2) :
    ∀ j, NativePositionWords (nativePositionTrackLabels base j).2
  | 0 => seed
  | j+1 => nativePositionShellRowsP (nativePositionTrackLabels base j).2 nativePositionLocalWordLabels
      D g (j₀+j) (nativePositionPlaneTrack base D g w j₀ seed j)
      (nativePositionPrescribedContacts D g w (j₀+j+1))

private theorem tupleSector_zero {r : ℕ} (i : Fin (r+1)) :
    nativePositionTupleSector (0 : Fin 2) i = 0 := by
  refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- The ordinary plane rows depend only on the ordinary incoming sector. -/
theorem nativePositionShellRowsP_zero_congr
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U V : NativePositionWords labels)
    (a : ∀ m, C m → ℂ) (h : ∀ x, U 0 x = V 0 x) :
    nativePositionShellRowsP labels contacts D g j U a 0 =
      nativePositionShellRowsP labels contacts D g j V a 0 := by
  have hAll : ∀ n (hn : n = 0) (x : I n), U n x = V n x := by
    intro n hn
    subst hn
    exact h
  funext l
  cases l with
  | carry i b =>
    simp only [nativePositionShellRowsP, nativePositionShellCoefficients, h i]
    rfl
  | wick r p K hK b =>
    have hp : (fun i => U _ (p i)) = (fun i => V _ (p i)) :=
      funext fun i => hAll _ (tupleSector_zero i) _
    simp only [nativePositionShellRowsP, nativePositionShellCoefficients, hp]
    rfl
  | contact c => rfl

/-- A finite split mass gives a finite spatial integral at every label. -/
theorem nativePositionPlane_integral_lt_top_of_mass {I : Fin 2 → Type*}
    (labels : NativePositionWordLabels I) (κ ρ R : ℝ) (hρ : 0 < ρ) (hR : 0 < R) (m : Fin 2)
    (U : NativePositionWords labels)
    (h : nativePositionPlaneIrrelevantMass labels κ ρ R m U +
      nativePositionPlaneRelevantMass labels κ ρ R m U < ⊤) (l : I m) :
    (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U m l).variation) < ⊤ := by
  rw [← nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant] at h
  have hRow := (ENNReal.le_tsum (f := fun n =>
    ENNReal.ofReal (ρ^(labels.degree m n) * (Real.sqrt R)^(labels.degree m n) *
      R^(ordinaryJetOrder (labels.directions m n) + m.val) / R^2) *
    ∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U m n).variation) l).trans_lt h
  have hp : ENNReal.ofReal (ρ^(labels.degree m l) * (Real.sqrt R)^(labels.degree m l) *
      R^(ordinaryJetOrder (labels.directions m l) + m.val) / R^2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact lt_top_iff_ne_top.mpr fun htop => by
    rw [htop, ENNReal.mul_top hp] at hRow
    exact lt_irrefl _ hRow

/-- **The ordinary plane step on the remainder.** In the ordinary sector,
with the degree weight `ρ ≥ 16√Γ` and the inverse output normalization
at most `17/16`, the outgoing irrelevant mass is at most
`3/5·X + 32C·Y + u·(X+Y) + 64Cθ·(X+Y)²`, where `X` and `Y` are the
incoming irrelevant and relevant masses and `u` the unary factor; the
outgoing relevant mass is the prescribed contact mass. Only the ordinary
incoming sector enters. -/
theorem selectedPositionPlaneShell_ordinaryRemainder_step
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ‖((packet7C3NativeOrdinaryHistory D g).normalization j)⁻¹‖ ≤ 17/16 →
      ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      ∀ {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels)
        (a : ∀ n, NativePositionLocalLabel n → ℂ),
      (∀ m l k, (labels.directions m l k).length ≤ 2) →
      (∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U 0 l).variation) < ⊤) →
      let X := nativePositionPlaneIrrelevantMass labels κ ρ R 0 U
      let Y := nativePositionPlaneRelevantMass labels κ ρ R 0 U
      ENNReal.ofReal θ * (X + Y) ≤ 1/2 →
      let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
      let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U a
      nativePositionPlaneIrrelevantMass new κ ρ (R/2) 0 rows ≤
          (3/5 : ℝ≥0∞) * X + 32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * Y +
          ENNReal.ofReal (512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ) * (X + Y) +
          64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * (X + Y)^2 ∧
      nativePositionPlaneRelevantMass new κ ρ (R/2) 0 rows ≤
        nativeJetPlaneFamilyMass (nativePositionLocalWordLabels.degree 0) κ ρ (R/2) (R/2)
          (nativePositionLocalWordLabels.directions 0)
          (nativePositionContactAtoms nativePositionLocalWordLabels a 0) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneShell_irrelevantMass_step P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j
  dsimp only
  intro hz hN κ hκ hcap ρ hρ hρΓ I labels U a hDirs hWin hSmall
  -- Replace the source sector by zero; the ordinary rows do not see it.
  let U' : NativePositionWords labels := fun n =>
    Fin.cases (motive := fun n => ∀ l : I n,
      VectorMeasure ((Fin (labels.degree n l) ⊕ Fin n.val) → ℝ × ℝ) ℂ) (U 0) (fun _ _ => 0) n
  have hU' : ∀ x, U' 0 x = U 0 x := fun _ => rfl
  have hWin' : ∀ n l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x)
      ∂(U' n l).variation) < ⊤ := by
    intro n
    induction n using Fin.cases with
    | zero => exact hWin
    | succ k =>
      intro l
      simp [U', VectorMeasure.variation_zero, lintegral_zero_measure]
  have hRows := nativePositionShellRowsP_zero_congr labels nativePositionLocalWordLabels
    (packet7C3SelectedChart P i) g j U' U a hU'
  have hS : Real.sqrt (‖((packet7C3NativeOrdinaryHistory (packet7C3SelectedChart P i) g).normalization
      j)⁻¹‖/2) ≤ 3/4 := by
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 3/4)]
    linarith
  have hsqrt : 0 ≤ Real.sqrt Γ := Real.sqrt_nonneg _
  have hReserve : ρ * Real.sqrt (‖((packet7C3NativeOrdinaryHistory (packet7C3SelectedChart P i) g).normalization
      j)⁻¹‖/2) + ρ/4 ≤ ρ := by nlinarith
  have hGram : Γ ≤ (ρ/4)^2 := by
    have h1 : Real.sqrt Γ ^ 2 = Γ := Real.sq_sqrt (zero_le_one.trans hΓ)
    nlinarith
  have hTree : ρ * Real.sqrt (‖((packet7C3NativeOrdinaryHistory (packet7C3SelectedChart P i) g).normalization
      j)⁻¹‖/2) + 4 * Real.sqrt Γ ≤ ρ := by nlinarith
  have hM := nativeJetPlaneFamilyMass_eq_irrelevant_add_relevant labels κ ρ ((2 : ℝ)^j)⁻¹ 0 U
  have h := hStep i g j hz κ hκ hcap labels U' a 0 ρ ρ hρ
    (by simpa using hN) (by simpa using hReserve) hGram (by simpa using hTree) hDirs hWin'
  dsimp only at h
  simp only [Fin.isValue, ↓reduceIte, one_pow, one_smul] at h
  obtain ⟨h1, h2⟩ := h ((mul_le_mul' le_rfl hM.le).trans hSmall)
  have hIrrRows : nativePositionPlaneIrrelevantMass
      (nativePositionShellWordLabels labels nativePositionLocalWordLabels) κ ρ (((2 : ℝ)^j)⁻¹/2) 0
      (nativePositionShellRowsP labels nativePositionLocalWordLabels (packet7C3SelectedChart P i) g j U a) =
      nativePositionPlaneIrrelevantMass
      (nativePositionShellWordLabels labels nativePositionLocalWordLabels) κ ρ (((2 : ℝ)^j)⁻¹/2) 0
      (nativePositionShellRowsP labels nativePositionLocalWordLabels (packet7C3SelectedChart P i) g j U' a) := by
    unfold nativePositionPlaneIrrelevantMass
    rw [hRows]
  have hRelRows : nativePositionPlaneRelevantMass
      (nativePositionShellWordLabels labels nativePositionLocalWordLabels) κ ρ (((2 : ℝ)^j)⁻¹/2) 0
      (nativePositionShellRowsP labels nativePositionLocalWordLabels (packet7C3SelectedChart P i) g j U a) =
      nativePositionPlaneRelevantMass
      (nativePositionShellWordLabels labels nativePositionLocalWordLabels) κ ρ (((2 : ℝ)^j)⁻¹/2) 0
      (nativePositionShellRowsP labels nativePositionLocalWordLabels (packet7C3SelectedChart P i) g j U' a) := by
    unfold nativePositionPlaneRelevantMass
    rw [hRows]
  rw [hIrrRows, hRelRows]
  refine ⟨h1.trans_eq ?_, h2⟩
  let Mass := nativeJetPlaneFamilyMass (labels.degree 0) κ ρ ((2 : ℝ)^j)⁻¹ ((2 : ℝ)^j)⁻¹
    (labels.directions 0) (U 0)
  change (3/5 : ℝ≥0∞) * nativePositionPlaneIrrelevantMass labels κ ρ ((2 : ℝ)^j)⁻¹ 0 U +
      32 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) *
        nativePositionPlaneRelevantMass labels κ ρ ((2 : ℝ)^j)⁻¹ 0 U +
      ENNReal.ofReal (512 * Γ / ρ ^ 2 * nativePositionPlaneTrimConstant κ) * Mass +
      64 * ENNReal.ofReal (nativePositionPlaneTrimConstant κ) * ENNReal.ofReal θ * Mass * Mass = _
  have hMass : Mass = _ := hM
  rw [hMass]
  ring

private theorem ennreal_ofReal_step_eq (c₁ c₂ c₃ c₄ a b : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂)
    (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ENNReal.ofReal c₁ * ENNReal.ofReal a + ENNReal.ofReal c₂ * ENNReal.ofReal b +
        ENNReal.ofReal c₃ * (ENNReal.ofReal a + ENNReal.ofReal b) +
        ENNReal.ofReal c₄ * (ENNReal.ofReal a + ENNReal.ofReal b)^2 =
      ENNReal.ofReal (c₁*a + c₂*b + c₃*(a+b) + c₄*(a+b)^2) := by
  rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_pow (add_nonneg ha hb),
    ← ENNReal.ofReal_mul h₁, ← ENNReal.ofReal_mul h₂, ← ENNReal.ofReal_mul h₃,
    ← ENNReal.ofReal_mul h₄, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;>
    positivity

/-- **X4, ordinary sector: the uniform size of the plane remainder.**
Constants `θ Γ κ₀` come from the member; then the spatial exponent `κ`,
the degree weight `ρ` (large enough that the unary factor is at most
`1/4`), the quartic guard constant `Q` and the seed constant `B₀` are
fixed; then one constant `A` and one disc radius `δ` are chosen, before
the chart, the coupling, the chirality, the initial depth, the seed
labels and the seed. Along the run guards (step ratio at most `1/2`,
inverse output normalization at most `17/16`) and the prefix guard on
the prescribed running quartic, the irrelevant remainder and the
relevant (contact) part of the ordinary plane track stay below `A‖g‖`
at every depth up to `J`, under the guards at the depths below `J`
(prefix form: the bound at depth `j ≤ J` consumes only the guards of the
steps `k < j`). The contraction of the remainder is `3/5 + 1/4 = 17/20`. -/
theorem selectedPositionPlaneTrack_ordinaryRemainder_le_upTo
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 →
    ∀ Q B₀ : ℝ, 0 ≤ Q → 0 ≤ B₀ →
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2)
      (J : ℕ),
      let D := packet7C3SelectedChart P i
      ‖g‖ < δ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ k < J, ‖nativeStepRatio D g (j₀+k)‖ ≤ 1/2) →
      (∀ k < J, ‖((packet7C3NativeOrdinaryHistory D g).normalization (j₀+k))⁻¹‖ ≤ 17/16) →
      (∀ k < J, ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (j₀+k+1)).quartic /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ Q * ‖g‖) →
      nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      ∀ j ≤ J, nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (A * ‖g‖) ∧
        nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (A * ‖g‖) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hStep⟩ := selectedPositionPlaneShell_ordinaryRemainder_step P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro κ hκ hcap ρ hρ hρΓ hUnaryFactor Q B₀ hQ hB₀
  let Cr := nativePositionPlaneTrimConstant κ
  have hCr : 0 ≤ Cr := nativePositionPlaneTrimConstant_nonneg κ
  let B := max B₀ (ρ^4 * Q)
  have hB : 0 ≤ B := le_max_of_le_left hB₀
  let A := 40/3 * (32*Cr + 1) * B + B + 1
  have hA : 0 < A := by positivity
  let K := 64*Cr*θ*(A+B)^2
  have hK : 0 ≤ K := by positivity
  let δ := min (1/(2*θ*(A+B))) (3*A/(40*(K+1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨A, δ, hA, hδ, ?_⟩
  intro i g w j₀ base seed J D hg hDirs hz hN hq hIrr0 hRel0
  set t := ‖g‖ with ht_def
  have ht : 0 ≤ t := norm_nonneg g
  have hBA : B ≤ A := by
    have : 0 ≤ 40/3 * (32*Cr + 1) * B := by positivity
    show B ≤ 40/3 * (32*Cr + 1) * B + B + 1
    linarith
  have h1 : (32*Cr + 1/4) * B ≤ 3/40 * A := by
    have : (32*Cr + 1/4) * B ≤ (32*Cr + 1) * B := by nlinarith
    show (32*Cr + 1/4) * B ≤ 3/40 * (40/3 * (32*Cr + 1) * B + B + 1)
    nlinarith
  have h2 : K * t ≤ 3/40 * A := by
    have hδ2 : t ≤ 3*A/(40*(K+1)) := hg.le.trans (min_le_right _ _)
    have hK1 : 0 < 40*(K+1) := by positivity
    rw [le_div_iff₀ hK1] at hδ2
    nlinarith
  have h3 : θ * ((A + B) * t) ≤ 1/2 := by
    have hδ1 : t ≤ 1/(2*θ*(A+B)) := hg.le.trans (min_le_left _ _)
    have hpos : 0 < 2*θ*(A+B) := by positivity
    rw [le_div_iff₀ hpos] at hδ1
    nlinarith
  have hReal : 3/5*(A*t) + 32*Cr*(B*t) + 1/4*(A*t + B*t) + 64*Cr*θ*(A*t + B*t)^2 ≤ A*t := by
    have hsq : 64*Cr*θ*(A*t + B*t)^2 = K*t*t := by simp only [K]; ring
    rw [hsq]
    nlinarith [mul_le_mul_of_nonneg_right h1 ht, mul_le_mul_of_nonneg_right h2 ht]
  have e₁ : (3/5 : ℝ≥0∞) = ENNReal.ofReal (3/5) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have e₂ : (32 : ℝ≥0∞) * ENNReal.ofReal Cr = ENNReal.ofReal (32*Cr) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have e₄ : (64 : ℝ≥0∞) * ENNReal.ofReal Cr * ENNReal.ofReal θ = ENNReal.ofReal (64*Cr*θ) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]; simp
  have hcu : ENNReal.ofReal (512*Γ/ρ^2 * Cr) ≤ ENNReal.ofReal (1/4) :=
    ENNReal.ofReal_le_ofReal hUnaryFactor
  have key : ∀ j ≤ J, nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
        ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
          ENNReal.ofReal (A * t) ∧
      nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
        ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
          ENNReal.ofReal (B * t) := by
    intro j hjJ
    induction j with
    | zero =>
      exact ⟨hIrr0.trans (ENNReal.ofReal_le_ofReal (by nlinarith [le_max_left B₀ (ρ^4*Q)])),
        hRel0.trans (ENNReal.ofReal_le_ofReal (by nlinarith [le_max_left B₀ (ρ^4*Q)]))⟩
    | succ j ih =>
      have hjk : j < J := hjJ
      obtain ⟨hX, hY⟩ := ih hjk.le
      have hR : (0 : ℝ) < ((2 : ℝ)^(j₀+j))⁻¹ := by positivity
      have hRad : ((2 : ℝ)^(j₀+(j+1)))⁻¹ = ((2 : ℝ)^(j₀+j))⁻¹/2 := by
        rw [← add_assoc, pow_succ, mul_inv, div_eq_mul_inv]
      have hFin : nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
            ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) +
          nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
            ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) < ⊤ :=
        (add_le_add hX hY).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
      have hWin := nativePositionPlane_integral_lt_top_of_mass (nativePositionTrackLabels base j).2
        κ ρ ((2 : ℝ)^(j₀+j))⁻¹ hρ hR 0 (nativePositionPlaneTrack base D g w j₀ seed j) hFin
      have hSmall : ENNReal.ofReal θ *
          (nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
            ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) +
          nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
            ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j)) ≤ 1/2 := by
        calc
          _ ≤ ENNReal.ofReal θ * (ENNReal.ofReal (A*t) + ENNReal.ofReal (B*t)) :=
            mul_le_mul' le_rfl (add_le_add hX hY)
          _ = ENNReal.ofReal (θ * ((A+B)*t)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hθ.le]
            ring_nf
          _ ≤ ENNReal.ofReal (1/2) := ENNReal.ofReal_le_ofReal h3
          _ = 1/2 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      obtain ⟨hI, hRl⟩ := hStep i g (j₀+j) (hz j hjk) (hN j hjk) κ hκ hcap ρ hρ hρΓ
        (nativePositionTrackLabels base j).2 (nativePositionPlaneTrack base D g w j₀ seed j)
        (nativePositionPrescribedContacts D g w (j₀+j+1))
        (nativePositionTrackLabels_directions_length_le_two base hDirs j) hWin hSmall
      rw [e₁, e₂, e₄] at hI
      rw [hRad]
      constructor
      · refine hI.trans ?_
        calc
          _ ≤ ENNReal.ofReal (3/5) * ENNReal.ofReal (A*t) + ENNReal.ofReal (32*Cr) * ENNReal.ofReal (B*t) +
              ENNReal.ofReal (1/4) * (ENNReal.ofReal (A*t) + ENNReal.ofReal (B*t)) +
              ENNReal.ofReal (64*Cr*θ) * (ENNReal.ofReal (A*t) + ENNReal.ofReal (B*t))^2 := by
            gcongr
          _ = ENNReal.ofReal (3/5*(A*t) + 32*Cr*(B*t) + 1/4*(A*t + B*t) + 64*Cr*θ*(A*t + B*t)^2) :=
            ennreal_ofReal_step_eq _ _ _ _ _ _ (by norm_num) (by positivity) (by norm_num)
              (by positivity) (by positivity) (by positivity)
          _ ≤ ENNReal.ofReal (A*t) := ENNReal.ofReal_le_ofReal hReal
      · refine hRl.trans ?_
        rw [nativePositionPrescribedOrdinaryContacts_planeMass D g w (j₀+j+1) κ ρ _ (half_pos hR)]
        calc
          _ ≤ ENNReal.ofReal (ρ^4) * ENNReal.ofReal (Q * t) := by
            refine mul_le_mul' le_rfl ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hq j hjk)
          _ = ENNReal.ofReal (ρ^4 * Q * t) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
          _ ≤ ENNReal.ofReal (B * t) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
  intro j hjJ
  obtain ⟨hX, hY⟩ := key j hjJ
  exact ⟨hX, hY.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBA ht))⟩

/-- **X4, ordinary sector, all depths.** The guards at every depth give the
bound at every depth (`selectedPositionPlaneTrack_ordinaryRemainder_le_upTo`
with `J = j`). -/
theorem selectedPositionPlaneTrack_ordinaryRemainder_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∀ ρ : ℝ, 0 < ρ → 16 * Real.sqrt Γ ≤ ρ →
      512*Γ/ρ^2 * nativePositionPlaneTrimConstant κ ≤ 1/4 →
    ∀ Q B₀ : ℝ, 0 ≤ Q → 0 ≤ B₀ →
    ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
      (base : Σ I : Fin 2 → Type, NativePositionWordLabels I) (seed : NativePositionWords base.2),
      let D := packet7C3SelectedChart P i
      ‖g‖ < δ →
      (∀ m l k, (base.2.directions m l k).length ≤ 2) →
      (∀ k, ‖nativeStepRatio D g (j₀+k)‖ ≤ 1/2) →
      (∀ k, ‖((packet7C3NativeOrdinaryHistory D g).normalization (j₀+k))⁻¹‖ ≤ 17/16) →
      (∀ k, ‖((packet7C3NativeOrdinaryHistory D g).localCoefficients (j₀+k+1)).quartic /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2‖ ≤ Q * ‖g‖) →
      nativePositionPlaneIrrelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      nativePositionPlaneRelevantMass base.2 κ ρ ((2 : ℝ)^j₀)⁻¹ 0 seed ≤ ENNReal.ofReal (B₀ * ‖g‖) →
      ∀ j, nativePositionPlaneIrrelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (A * ‖g‖) ∧
        nativePositionPlaneRelevantMass (nativePositionTrackLabels base j).2 κ ρ
          ((2 : ℝ)^(j₀+j))⁻¹ 0 (nativePositionPlaneTrack base D g w j₀ seed j) ≤
            ENNReal.ofReal (A * ‖g‖) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, h⟩ := selectedPositionPlaneTrack_ordinaryRemainder_le_upTo P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, fun κ hκ hcap ρ hρ hρΓ hU Q B₀ hQ hB₀ => ?_⟩
  obtain ⟨A, δ, hA, hδ, hT⟩ := h κ hκ hcap ρ hρ hρΓ hU Q B₀ hQ hB₀
  refine ⟨A, δ, hA, hδ, ?_⟩
  intro i g w j₀ base seed D hg hDirs hz hN hq h1 h2 j
  exact hT i g w j₀ base seed j hg hDirs (fun k _ => hz k) (fun k _ => hN k) (fun k _ => hq k)
    h1 h2 j le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
