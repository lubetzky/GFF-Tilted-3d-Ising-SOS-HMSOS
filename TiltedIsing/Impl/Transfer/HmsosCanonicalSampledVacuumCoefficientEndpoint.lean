-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumPlanarEngineering
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedMarkedAllocation
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarWord
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedMeasuredInputs
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarFibre
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOrdinaryHistoryInput
import all TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOrdinaryLift
import Mathlib.Tactic.Ring

/-! # One allocated field-free endpoint on its signed lift fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Move the position-independent jet and degree powers outside
the signed word sum. -/
theorem hmsosSampledShell_planarVacuumChild_eq_wordWeight {n : ℕ}
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (ρ s : ℝ)
    (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    let χ (l : JetLeg) := if l.1.val % 2 = 0 then (τ (infraredLabelFlavor l.1))⁻¹
      else τ (infraredLabelFlavor l.1)
    let W : ℝ := ρ ^ n * (Real.sqrt s) ^ n * s ^ jetWordOrder α
    hmsosSampledShell_planarVacuumChild τ ρ s K α x =
      (W : ℂ) * (((∏ l, χ (α l) (x l)) * (n.factorial : ℂ)⁻¹) * K α x) := by
  intro χ W
  simp only [hmsosSampledShell_planarVacuumChild, W, χ, Complex.ofReal_mul, Complex.ofReal_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, jetWordOrder, mul_pow, div_eq_mul_inv,
    ]
  ac_rfl

/-- The allocated measured coefficient reads the same engineered
child as the atom. An empty label fibre fixes the ordinary pivot
and is translation invariant. A nonempty label fibre retains all
absolute marked lifts. -/
theorem HmsosFiniteSourceCertificate.vacuumAllocatedEndpointAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (v : LiquidHoneycombWeights) (hv : v ∈ W.weights)
    (j : ℕ) {E : Finset CoefficientRgEdge} {n m : ℕ} (e : Fin m → E)
    (Γ : AddSubgroup (ℤ × ℤ)) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (hn : 2 ≤ n) (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (mask : (Fin n → JetLeg) → Prop) (hMask : mask α)
    (pivot : Fin n) (b : ℤ × ℤ) (ordinary : ℂ) (ρ : ℝ) :
    let Q := B.bulk β hlarge hβ ξ hξ v hv
    letI := Q.ord
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let H := Q.matched.prescribedHistory
    let V := Q.matched.initialInteraction
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell j
    let U := sourceRGSourceFreeInput D g H V j
    let δ := sourceRGSourceFieldDifference D g H V (F := E)
      (coefficientRgFirstStepSourceField Q.kernel D.shell.p) j
    let χ (l : JetLeg) := if l.1.val % 2 = 0 then (τ (infraredLabelFlavor l.1))⁻¹
      else τ (infraredLabelFlavor l.1)
    let X := {z : Fin n → ℤ × ℤ // ∀ l, (z l : Q[Γ]) = x l}
    let Y := {z : Fin n → ℤ × ℤ // (∀ l, (z l : Q[Γ]) = x l) ∧ (m = 0 → z pivot = b)}
    let O := {z : Fin n → ℤ × ℤ // (∀ l, (z l : Q[Γ]) = x l) ∧ z pivot = b}
    let mark (A : CoefficientRgFiniteSource E) := ∑' z : X,
      ((∏ l, χ (α l) (z.val l)) * (n.factorial : ℂ)⁻¹) * δ A n α z.val
    let ord (z : O) := ((∏ l, χ (α l) (z.val l)) * (n.factorial : ℂ)⁻¹) * U.value n α z.val
    let W : ℝ := ρ ^ n * (Real.sqrt s) ^ n * s ^ jetWordOrder α
    let child := hmsosSampledShell_planarVacuumChild τ ρ s
      (fun a z => sourceRGMixedRunningChild D g H V Q.kernel j mask a z (Subtype.val ∘ e)) α
    (Summable (fun z => ‖ord z‖) ∧ HasSum ord ordinary) →
    (m = 0 → ∀ z t, child (fun l => z l + t) = child z) ∧
    (Summable fun z : Y => ‖child z.val‖) ∧
    HasSum (fun z : Y => child z.val)
      (coefficientRgSourceTaylorReadout (fun A => (W : ℂ) * (ordinary + mark A)) e) := by
  intro Q
  let _ := Q.ord
  intro D g H V τ s U δ χ X Y O mark ord W child hOrd
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  let phase (z : Fin n → ℤ × ℤ) := ∏ l, χ (α l) (z l)
  have hPhase (z : X) : ‖phase z.val‖ ≤ 1 := by
    unfold phase
    rw [norm_prod]
    apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    intro l _
    unfold χ
    split
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · rw [hτ]
  obtain ⟨⟨p, hp⟩, hZero, hMark⟩ :=
    h.markedAllocationAt β hlarge hβ ξ hξ v hv j E Γ ⟨n, hn⟩ α x
      (fun z => phase z.val) hPhase
  have hZero' : mark 0 = 0 := hZero
  have hScaled :
      coefficientRgSourceTaylorReadout (fun A => (W : ℂ) * (ordinary + mark A)) e =
        (W : ℂ) * coefficientRgSourceTaylorReadout (fun A => ordinary + mark A) e := by
    have ha : AnalyticAt ℂ (fun A => ordinary + mark A) 0 :=
      analyticAt_const.fun_add hp.analyticAt
    unfold coefficientRgSourceTaylorReadout
    rw [show (fun A => (W : ℂ) * (ordinary + mark A)) =
      (fun A => (W : ℂ) • (ordinary + mark A)) from rfl,
      iteratedFDeriv_const_smul_apply' ha.contDiffAt, smul_apply, smul_eq_mul]
    ring
  have hChild (z : Fin n → ℤ × ℤ) : child z =
      (W : ℂ) * ((phase z * (n.factorial : ℂ)⁻¹) *
        sourceRGMixedRunningChild D g H V Q.kernel j mask α z (Subtype.val ∘ e)) :=
    hmsosSampledShell_planarVacuumChild_eq_wordWeight τ ρ s _ α z
  rw [hScaled]
  by_cases hm : m = 0
  · let F : Y ≃ O := ⟨fun z => ⟨z.val, z.property.1, z.property.2 hm⟩,
      fun z => ⟨z.val, z.property.1, fun _ => z.property.2⟩, fun _ => rfl, fun _ => rfl⟩
    have he (z : Y) : child z.val = (W : ℂ) * ord (F z) := by
      rw [hChild, sourceRGMixedRunningChild, ite_eq_left hMask, ite_eq_left hm]
      rfl
    have hValue : coefficientRgSourceTaylorReadout (fun A => ordinary + mark A) e = ordinary := by
      cases m with
      | zero => rw [coefficientRgSourceTaylorReadout_zero_order, hZero', add_zero]
      | succ m => exact (Nat.succ_ne_zero m hm).elim
    refine ⟨?_, ?_, ?_⟩
    · intro _ z t
      rw [hChild, hChild, sourceRGMixedRunningChild, sourceRGMixedRunningChild,
        ite_eq_left hMask, ite_eq_left hMask, ite_eq_left hm, ite_eq_left hm]
      have hg := sampledMixed_gaugedOrdinary_translate U θ α z t
      change U.value n α (fun l => z l + t) * phase (fun l => z l + t) =
        U.value n α z * phase z at hg
      have hFactor (w : Fin n → ℤ × ℤ) :
          (phase w * (n.factorial : ℂ)⁻¹) * U.value n α w =
            (n.factorial : ℂ)⁻¹ * (U.value n α w * phase w) := by ring
      rw [hFactor, hFactor, hg]
    · refine (F.summable_iff.mpr (hOrd.1.mul_left ‖(W : ℂ)‖)).congr ?_
      intro z
      rw [he, norm_mul]
      rfl
    · rw [hValue]
      exact (F.hasSum_iff.mpr (hOrd.2.mul_left (W : ℂ))).congr_fun he
  · let F : Y ≃ X := ⟨fun z => ⟨z.val, z.property.1⟩,
      fun z => ⟨z.val, z.property, fun h => (hm h).elim⟩, fun _ => rfl, fun _ => rfl⟩
    let row (z : X) := (phase z.val * (n.factorial : ℂ)⁻¹) *
      sourceRGMixedRunningChild D g H V Q.kernel j (fun _ => True) α z.val (Subtype.val ∘ e)
    have he (z : Y) : child z.val = (W : ℂ) * row (F z) := by
      rw [hChild]
      simp only [row, F, Equiv.coe_fn_mk, sourceRGMixedRunningChild, ite_eq_left hMask, ite_true]
    have hLift : Summable (fun z => ‖row z‖) ∧
        coefficientRgSourceTaylorReadout (fun A => ordinary + mark A) e = ∑' z, row z :=
      hMark ordinary m e hm
    refine ⟨fun hn => (hm hn).elim, ?_, ?_⟩
    · refine (F.summable_iff.mpr (hLift.1.mul_left ‖(W : ℂ)‖)).congr ?_
      intro z
      rw [he, norm_mul]
      rfl
    · rw [hLift.2]
      exact (F.hasSum_iff.mpr (hLift.1.of_norm.hasSum.mul_left (W : ℂ))).congr_fun he

/-- A native field-free child is evaluated on the exact complete
degree and quotient word of the measured chart. -/
theorem HmsosFiniteSourceCertificate.vacuumMeasuredEndpointLiftAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B)
    (β : ℝ) (hlarge : B.β₀ ≤ β) (hβ : β ∈ ((FH K hK).slice β).betaRange)
    (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange)
    (v : LiquidHoneycombWeights) (hv : v ∈ W.weights)
    (j : ℕ) {E : Finset CoefficientRgEdge} {n m d : ℕ} (e : Fin m → E)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (k : Fin d) (hlen : n = 2 * (k.val + 1))
    (w : Fin n → JetLeg × Q[Γ]) (mask : (Fin n → JetLeg) → Prop)
    (hMask : mask (Prod.fst ∘ w)) (pivot : Fin n) (b : ℤ × ℤ)
    (hb : (b : Q[Γ]) = (w pivot).2) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) :
    let Q := B.bulk β hlarge hβ ξ hξ v hv
    letI := Q.ord
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let H := Q.matched.prescribedHistory
    let V := Q.matched.initialInteraction
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell j
    let U := sourceRGSourceFreeInput D g H V j
    let χ (l : JetLeg) := if l.1.val % 2 = 0 then (τ (infraredLabelFlavor l.1))⁻¹
      else τ (infraredLabelFlavor l.1)
    let gauge (k : ℕ) (a : Fin (k + 2) → JetLeg) (l : Fin (k + 1)) :=
      (χ (a l.succ)).compAddMonoidHom Γ.subtype
    ∀ (hs : 0 < s) (hU : U.FiniteAt κ ρ s) (hGauge : ∀ k a l z, ‖gauge k a l z‖ = 1),
    let chart := U.periodizedChart Γ gauge hGauge κ ρ s hκ hρ hs hU
    let α := Prod.fst ∘ w
    let x := Prod.snd ∘ w
    let q : HmsosSampledShellAbsoluteWord Γ d := ⟨k, w ∘ Fin.cast hlen.symm⟩
    let Y := {z : Fin n → ℤ × ℤ // (∀ l, (z l : Q[Γ]) = x l) ∧ (m = 0 → z pivot = b)}
    let child := hmsosSampledShell_planarVacuumChild τ ρ s
      (fun a z => sourceRGMixedRunningChild D g H V Q.kernel j mask a z (Subtype.val ∘ e)) α
    let P (A : CoefficientRgFiniteSource E) := hmsosSampledFiniteMixed_planarWord
      D g H V Q.kernel j A Γ (hmsosSampledFiniteMixed_liftPhase τ)
      (hmsosSampledFiniteMixed_toQuotientWord Γ q)
    let O := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s chart 0 (false, q)
    let f (A : CoefficientRgFiniteSource E) :=
      (hmsosSampledFiniteMixedWeight Γ s ρ q : ℂ) * (O + P A)
    (m = 0 → ∀ z t, child (fun l => z l + t) = child z) ∧
    (Summable fun z : Y => ‖child z.val‖) ∧
    HasSum (fun z : Y => child z.val) (coefficientRgSourceTaylorReadout f e) := by
  subst n
  intro Q
  let _ := Q.ord
  intro D g H V τ s U χ gauge hs hU hGauge chart α x q Y child P O f
  let n := 2 * (k.val + 1)
  have hn : 2 ≤ n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  let X := {z : Fin n → ℤ × ℤ // ∀ l, (z l : Q[Γ]) = x l}
  let Y₀ := {z : Fin n → ℤ × ℤ // (∀ l, (z l : Q[Γ]) = x l) ∧ z pivot = b}
  let phase (z : Fin n → ℤ × ℤ) := ∏ l, χ (α l) (z l)
  let δ := sourceRGSourceFieldDifference D g H V (F := E)
    (coefficientRgFirstStepSourceField Q.kernel D.shell.p) j
  let mark (A : CoefficientRgFiniteSource E) :=
    ∑' z : X, (phase z.val * (n.factorial : ℂ)⁻¹) * δ A n α z.val
  let ord (z : Y₀) := (phase z.val * (n.factorial : ℂ)⁻¹) * U.value n α z.val
  have hPack : hmsosSampledFiniteMixed_toQuotientWord Γ q =
      (⟨⟨n, hn⟩, fun l => (α l, x l)⟩ : Σ l : {n : ℕ // 2 ≤ n}, Fin l.val → JetLeg × Q[Γ]) := by
    change (⟨(⟨n, hn⟩ : {n : ℕ // 2 ≤ n}), q.2⟩ :
      Σ l : {n : ℕ // 2 ≤ n}, Fin l.val → JetLeg × Q[Γ]) = _
    apply congrArg (Sigma.mk (⟨n, hn⟩ : {n : ℕ // 2 ≤ n}))
    funext l
    exact Prod.eta _
  have hP (A : CoefficientRgFiniteSource E) : P A = mark A := by
    unfold P
    rw [hPack, hmsosSampledFiniteMixed_planarWord_eq_positionLifts D g H V Q.kernel j A Γ τ
      ⟨n, hn⟩ α x]
    unfold hmsosSampledShell_absolutePeriodization mark
    rw [← tsum_mul_left]
    apply tsum_congr
    intro z
    change (n.factorial : ℂ)⁻¹ * (δ A n α z.val * phase z.val) =
      (phase z.val * (n.factorial : ℂ)⁻¹) * δ A n α z.val
    ac_rfl
  have hOrd := hmsosSampledShell_ordinaryHistoryInput_hasSum_on_lifts U Γ θ hθ hκ hρ hs hU
    (2 * k.val) α x hGauge pivot b hb
  have hO := hmsosSampledShell_completeOrdinary_eq_physicalInput Γ τ κ ρ s chart q
  have hO' :
      O = (n.factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s chart (2 * k.val)
        (fun l => decide ((α l).1.val % 2 = 0)) α x := by
    have hRead (l : Fin (2 * k.val + 2)) :
        q.2 (Fin.cast (hmsosSampledShell_evenOrdinaryDegree_length q.1).symm l) = w l :=
      congrArg w (Fin.ext rfl)
    simp only [hRead] at hO
    simpa only [O, n, Nat.mul_succ, α, x, Function.comp_def, q] using hO
  have hOrd' : Summable (fun z => ‖ord z‖) ∧ HasSum ord O := by
    rw [hO']
    refine ⟨hOrd.1.congr (fun z : Y₀ => congrArg norm ?_), hOrd.2.congr_fun ?_⟩
    · change ((n.factorial : ℂ)⁻¹ * phase z.val) * U.value n α z.val = ord z
      exact congrArg (· * U.value n α z.val) (mul_comm _ _)
    · intro z
      change ord z = ((n.factorial : ℂ)⁻¹ * phase z.val) * U.value n α z.val
      exact congrArg (· * U.value n α z.val) (mul_comm _ _)
  have hF : f = fun A => ((ρ ^ n * (Real.sqrt s) ^ n * s ^ jetWordOrder α : ℝ) : ℂ) *
      (O + mark A) := by
    funext A
    rw [← hP]
    rfl
  rw [hF]
  exact h.vacuumAllocatedEndpointAt β hlarge hβ ξ hξ v hv j e Γ θ hθ hn α x mask hMask pivot b O ρ hOrd'

end TiltedIsing.Impl.Transfer

end
