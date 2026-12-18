-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridSeedAllocation
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCoefficientCoordinates
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumCoefficientEndpoint
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAbsoluteRows
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOrdinaryHistoryInput
import all TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOrdinaryLift
import Mathlib.Tactic

/-! # Seed endpoint lift and seed chart fibre

Seed versions of `HmsosFiniteSourceCertificate.vacuumAllocatedEndpointAt`,
`…vacuumMeasuredEndpointLiftAt` and `…vacuumCoefficientChartFibreAt`.

* `hmsosSampledShell_seedSiteWord`: the phased site word of the seed, written as the
  factorial times the canonical absolute periodization with the canonical leg characters
  (the form `hmsosSampledFiniteMixed_planarWord_eq_positionLifts` gives for the canonical
  word; for the two-slot row `physicalT3SourceWordRow` it is
  `GridModes.sourceWordRow_eq_absolutePeriodization`).
* `HmsosSampledSeedMarkedAllocationAt`: the marked-allocation reserve, the seed version of
  the conclusion of `HmsosFiniteSourceCertificate.markedAllocationAt` (canonical source:
  `HmsosFiniteSourceCertificate.markedEndpointTaylorAt`): the phased fibre sum of the
  source field difference is analytic at zero source, and its positive Taylor
  coefficients are the absolutely summable fibre sums of the intrinsic seed children.
  The canonical vanishing at zero is proved here from `h0`.

The proofs are the canonical ones with the certificate facts replaced by `hMarked`.
-/

public section

namespace TiltedIsing.Impl.RG

open Transfer Grassmann Dimers Lozenge MeasureTheory
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The phased absolute site word of the evolved seed at shell `j`: the factorial times
the absolute periodization with the canonical leg characters of `τ`. -/
@[expose] noncomputable def hmsosSampledShell_seedSiteWord
    (Γ : AddSubgroup (ℤ × ℤ)) (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (j : ℕ) {E : Finset CoefficientRgEdge}
    (A : CoefficientRgFiniteSource E) {d : ℕ} (q : HmsosSampledShellAbsoluteWord Γ d) : ℂ :=
  ((2 * (q.1.val + 1)).factorial : ℂ)⁻¹ *
    hmsosSampledShell_absolutePeriodization Γ
      (fun z => sourceRGSourceFieldDifference D g H V (δ₀ E) j A (2 * (q.1.val + 1))
          (fun i => (q.2 i).1) z *
        ∏ i, (if (q.2 i).1.1.val % 2 = 0 then (τ (infraredLabelFlavor (q.2 i).1.1))⁻¹
          else τ (infraredLabelFlavor (q.2 i).1.1)) (z i)) (fun i => (q.2 i).2)

/-- **The marked-allocation reserve** (seed version of the conclusion of
`HmsosFiniteSourceCertificate.markedAllocationAt`, without its proved vanishing at zero). -/
@[expose] def HmsosSampledSeedMarkedAllocationAt (Γ : AddSubgroup (ℤ × ℤ))
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (j : ℕ) (E : Finset CoefficientRgEdge) : Prop :=
  ∀ (f : {n : ℕ // 2 ≤ n}) (α : Fin f.val → JetLeg) (x : Fin f.val → Q[Γ]),
    let X := {z : Fin f.val → ℤ × ℤ // ∀ i, (z i : Q[Γ]) = x i}
    ∀ (φ : X → ℂ), (∀ z, ‖φ z‖ ≤ 1) →
    let mark (A : CoefficientRgFiniteSource E) := ∑' z : X,
      (φ z * (f.val.factorial : ℂ)⁻¹) *
        sourceRGSourceFieldDifference D g H V (δ₀ E) j A f.val α z.val
    AnalyticAt ℂ mark 0 ∧
    ∀ (ordinary : ℂ) (m : ℕ) (e : Fin m → E), m ≠ 0 →
      let row (z : X) := (φ z * (f.val.factorial : ℂ)⁻¹) *
        sourceRGSeedMixedRunningChild D g H V δ₀ j (fun _ => True) α z.val (Subtype.val ∘ e)
      Summable (fun z => ‖row z‖) ∧
      coefficientRgSourceTaylorReadout (fun u => ordinary + mark u) e = ∑' z, row z

/-- Seed version of `HmsosFiniteSourceCertificate.vacuumAllocatedEndpointAt`. -/
theorem hmsosSampledShell_seedAllocatedEndpoint
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h0 : ∀ E, δ₀ E 0 = fun _ _ _ => 0)
    (j : ℕ) {E : Finset CoefficientRgEdge} {n m : ℕ} (e : Fin m → E)
    (Γ : AddSubgroup (ℤ × ℤ)) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (hMarked : HmsosSampledSeedMarkedAllocationAt Γ D g H V δ₀ j E)
    (hn : 2 ≤ n) (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (mask : (Fin n → JetLeg) → Prop) (hMask : mask α)
    (pivot : Fin n) (b : ℤ × ℤ) (ordinary : ℂ) (ρ : ℝ) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell j
    let U := sourceRGSourceFreeInput D g H V j
    let δ := sourceRGSourceFieldDifference D g H V (δ₀ E) j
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
      (fun a z => sourceRGSeedMixedRunningChild D g H V δ₀ j mask a z (Subtype.val ∘ e)) α
    (Summable (fun z => ‖ord z‖) ∧ HasSum ord ordinary) →
    (m = 0 → ∀ z t, child (fun l => z l + t) = child z) ∧
    (Summable fun z : Y => ‖child z.val‖) ∧
    HasSum (fun z : Y => child z.val)
      (coefficientRgSourceTaylorReadout (fun A => (W : ℂ) * (ordinary + mark A)) e) := by
  intro τ s U δ χ X Y O mark ord W child hOrd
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
  obtain ⟨hp, hMark⟩ := hMarked ⟨n, hn⟩ α x (fun z => phase z.val) hPhase
  have hZero' : mark 0 = 0 := by
    have hδ : δ 0 = fun _ _ _ => 0 := sourceRGSourceFieldDifference_zero D g H V _ (h0 E) j
    simp only [mark, hδ, mul_zero, tsum_zero]
  have hScaled :
      coefficientRgSourceTaylorReadout (fun A => (W : ℂ) * (ordinary + mark A)) e =
        (W : ℂ) * coefficientRgSourceTaylorReadout (fun A => ordinary + mark A) e := by
    have ha : AnalyticAt ℂ (fun A => ordinary + mark A) 0 :=
      analyticAt_const.fun_add hp
    unfold coefficientRgSourceTaylorReadout
    rw [show (fun A => (W : ℂ) * (ordinary + mark A)) =
      (fun A => (W : ℂ) • (ordinary + mark A)) from rfl,
      iteratedFDeriv_const_smul_apply' ha.contDiffAt, smul_apply, smul_eq_mul]
    ring
  have hChild (z : Fin n → ℤ × ℤ) : child z =
      (W : ℂ) * ((phase z * (n.factorial : ℂ)⁻¹) *
        sourceRGSeedMixedRunningChild D g H V δ₀ j mask α z (Subtype.val ∘ e)) :=
    hmsosSampledShell_planarVacuumChild_eq_wordWeight τ ρ s _ α z
  rw [hScaled]
  by_cases hm : m = 0
  · let F : Y ≃ O := ⟨fun z => ⟨z.val, z.property.1, z.property.2 hm⟩,
      fun z => ⟨z.val, z.property.1, fun _ => z.property.2⟩, fun _ => rfl, fun _ => rfl⟩
    have he (z : Y) : child z.val = (W : ℂ) * ord (F z) := by
      rw [hChild, sourceRGSeedMixedRunningChild, ite_eq_left hMask, ite_eq_left hm]
      rfl
    have hValue : coefficientRgSourceTaylorReadout (fun A => ordinary + mark A) e = ordinary := by
      cases m with
      | zero => rw [coefficientRgSourceTaylorReadout_zero_order, hZero', add_zero]
      | succ m => exact (Nat.succ_ne_zero m hm).elim
    refine ⟨?_, ?_, ?_⟩
    · intro _ z t
      rw [hChild, hChild, sourceRGSeedMixedRunningChild, sourceRGSeedMixedRunningChild,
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
      sourceRGSeedMixedRunningChild D g H V δ₀ j (fun _ => True) α z.val (Subtype.val ∘ e)
    have he (z : Y) : child z.val = (W : ℂ) * row (F z) := by
      rw [hChild]
      simp only [row, F, Equiv.coe_fn_mk, sourceRGSeedMixedRunningChild, ite_eq_left hMask,
        ite_true]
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

/-- Seed version of `HmsosFiniteSourceCertificate.vacuumMeasuredEndpointLiftAt`, with the
seed site word in place of the canonical planar word. -/
theorem hmsosSampledShell_seedMeasuredEndpointLift
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h0 : ∀ E, δ₀ E 0 = fun _ _ _ => 0)
    (j : ℕ) {E : Finset CoefficientRgEdge} {n m d : ℕ} (e : Fin m → E)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (k : Fin d) (hlen : n = 2 * (k.val + 1))
    (w : Fin n → JetLeg × Q[Γ]) (mask : (Fin n → JetLeg) → Prop)
    (hMask : mask (Prod.fst ∘ w)) (pivot : Fin n) (b : ℤ × ℤ)
    (hb : (b : Q[Γ]) = (w pivot).2) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hMarked : HmsosSampledSeedMarkedAllocationAt Γ D g H V δ₀ j E) :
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
      (fun a z => sourceRGSeedMixedRunningChild D g H V δ₀ j mask a z (Subtype.val ∘ e)) α
    let P (A : CoefficientRgFiniteSource E) := hmsosSampledShell_seedSiteWord Γ D g H V δ₀ τ j A q
    let O := hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s chart 0 (false, q)
    let f (A : CoefficientRgFiniteSource E) :=
      (hmsosSampledFiniteMixedWeight Γ s ρ q : ℂ) * (O + P A)
    (m = 0 → ∀ z t, child (fun l => z l + t) = child z) ∧
    (Summable fun z : Y => ‖child z.val‖) ∧
    HasSum (fun z : Y => child z.val) (coefficientRgSourceTaylorReadout f e) := by
  subst n
  intro τ s U χ gauge hs hU hGauge chart α x q Y child P O f
  let n := 2 * (k.val + 1)
  have hn : 2 ≤ n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  let X := {z : Fin n → ℤ × ℤ // ∀ l, (z l : Q[Γ]) = x l}
  let Y₀ := {z : Fin n → ℤ × ℤ // (∀ l, (z l : Q[Γ]) = x l) ∧ z pivot = b}
  let phase (z : Fin n → ℤ × ℤ) := ∏ l, χ (α l) (z l)
  let δ := sourceRGSourceFieldDifference D g H V (δ₀ E) j
  let mark (A : CoefficientRgFiniteSource E) :=
    ∑' z : X, (phase z.val * (n.factorial : ℂ)⁻¹) * δ A n α z.val
  let ord (z : Y₀) := (phase z.val * (n.factorial : ℂ)⁻¹) * U.value n α z.val
  have hP (A : CoefficientRgFiniteSource E) : P A = mark A := by
    unfold P hmsosSampledShell_seedSiteWord hmsosSampledShell_absolutePeriodization
    rw [← tsum_mul_left]
    exact tsum_congr fun z => by
      change (n.factorial : ℂ)⁻¹ * (δ A n α z.val * phase z.val) =
        (phase z.val * (n.factorial : ℂ)⁻¹) * δ A n α z.val
      ring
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
  exact hmsosSampledShell_seedAllocatedEndpoint D g H V δ₀ h0 j e Γ θ hθ hMarked hn α x mask
    hMask pivot b O ρ hOrd'

private theorem seedCoefficient_fibreTransport
    {X B Z I : Type*} (E : X ≃ B) (read : X → Z) (lift : B → Z)
    (hWord : ∀ z, read z = lift (E z))
    (measure : ℂ) (planar principal : Z → ℂ) (long : Z × I → ℂ)
    (h : Summable (fun z : B => ‖planar (lift z)‖) ∧
      Summable (fun z : B => ‖principal (lift z)‖) ∧
      Summable (fun z : B × I => ‖long (lift z.1, z.2)‖) ∧
      measure - (∑' z : B, planar (lift z)) =
        (∑' z : B, principal (lift z)) + ∑' z : B × I, long (lift z.1, z.2)) :
    Summable (fun z : X => ‖planar (read z)‖) ∧
      Summable (fun z : X => ‖principal (read z)‖) ∧
      Summable (fun z : X × I => ‖long (read z.1, z.2)‖) ∧
      measure - (∑' z : X, planar (read z)) =
        (∑' z : X, principal (read z)) + ∑' z : X × I, long (read z.1, z.2) := by
  let E' := E.prodCongr (Equiv.refl I)
  let f (z : B × I) := long (lift z.1, z.2)
  have hp (z : X) : planar (read z) = planar (lift (E z)) :=
    congrArg planar (hWord z)
  have hr (z : X) : principal (read z) = principal (lift (E z)) :=
    congrArg principal (hWord z)
  have hl (z : X × I) : long (read z.1, z.2) = f (E' z) :=
    congrArg (fun a => long (a, z.2)) (hWord z.1)
  refine ⟨(E.summable_iff.mpr h.1).congr (fun z => congrArg norm (hp z).symm),
    (E.summable_iff.mpr h.2.1).congr (fun z => congrArg norm (hr z).symm),
    (E'.summable_iff.mpr h.2.2.1).congr (fun z => congrArg norm (hl z).symm), ?_⟩
  rw [(tsum_congr hp).trans (E.tsum_eq (planar ∘ lift)),
    (tsum_congr hr).trans (E.tsum_eq (principal ∘ lift)),
    (tsum_congr hl).trans (E'.tsum_eq f)]
  exact h.2.2.2

private theorem seedCoefficientChartFibre_compatible
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h0 : ∀ E, δ₀ E 0 = fun _ _ _ => 0)
    (j d : ℕ) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ kShell c₁ cΓ cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc : 0 < cg) (hcost : cΓ ≤ cg)
    (E : Finset CoefficientRgEdge) (hMarked : HmsosSampledSeedMarkedAllocationAt Γ D g H V δ₀ j E) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell j
    let U := sourceRGSourceFreeInput D g H V j
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
      else τ (infraredLabelFlavor a.1)
    let gauge (k : ℕ) (a : Fin (k + 2) → JetLeg) (l : Fin (k + 1)) :=
      (χ (a l.succ)).compAddMonoidHom Γ.subtype
    ∀ (hs : 0 < s) (hU : U.FiniteAt κ ρ s) (hGauge : ∀ k a l z, ‖gauge k a l z‖ = 1),
    jetWickAdaptedRadius D j < Real.pi → SourceRGShellBounds D j kShell c₁ cΓ (g j) →
    let chart := U.periodizedChart Γ gauge hGauge κ ρ s hκ hρ hs hU
    let P (A : CoefficientRgFiniteSource E) (q : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledShell_seedSiteWord Γ D g H V δ₀ τ j A q
    ∀ (r m : ℕ) (p : HmsosSampledShellVacuumRetainedIndex d (r + 1)) (e : Fin (m + 1) → E),
    let u := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cg * s)
    let t := hmsosSampledShell_vacuumRetainedDatum (Nat.succ_pos r) p
    let role := jetKernelOneStepInputRole t.selection
      (fun i l => jetKernelOneStepColorRepresentative (t.color i l))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let Y := (i : Fin (r + 1)) → Fin (2 * ((p.1 i).val + 1)) → JetLeg × Q[Γ]
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let L := Fin (q + q + n) → JetLeg × Q[Γ]
    let F : Y ≃ L := hmsosSampledShell_vacuumOccurrenceWords t (JetLeg × Q[Γ])
    let keep (y : Y) := ∀ i l, decide ((y i l).1.1.val % 2 = 0) = p.2.val i l
    let A := Fin (m + 1) → Fin (r + 1)
    let I := JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex
    let c := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
    let labels (o : A) (i : Fin (r + 1)) := (Fintype.equivFin {l : Fin (m + 1) // o l = i}).symm
    let pins (o : A) := Finset.univ.image o
    let Image (o : A) := {d : Fin (r + 1) → Γ // d (o 0) = 0 ∧ ∀ i ∉ pins o, d i = 0}
    let child (o : A) (i : Fin (r + 1)) :=
      hmsosSampledShell_planarVacuumChild τ ρ s
        (fun a x => sourceRGSeedMixedRunningChild D g H V δ₀ j (t.mask i) a x
          (fun l => (e (labels o i l).val).val))
    let value (y : Y) (o : A) (i : Fin (r + 1)) :=
      coefficientRgSourceTaylorReadout (fun a =>
        (hmsosSampledFiniteMixedWeight Γ s ρ ⟨p.1 i, y i⟩ : ℂ) *
          (hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s chart 0 (false, ⟨p.1 i, y i⟩) +
            P a ⟨p.1 i, y i⟩)) (fun l => e (labels o i l).val)
    let G := fun l v : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
      jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D (g j)).value l v
    let measured (y : Y) (o : A) (i : I) :=
      if keep y then
        let C := jetKernelOneStepCovariance u (F y ∘ Fin.castAdd n)
        (c * ∏ l, value y o l) * renormalizedVertexBBFChannel t.family C i.1.val i.2.val
      else 0
    let planar (o : A) (i : I) (z : Z) :=
      let C := jetKernelOneStepCovariance G (z ∘ Fin.castAdd n)
      (c * ∏ k, child o k (fun l => (z ((t.family.words k).get l)).1)
        (fun l => (z ((t.family.words k).get l)).2)) *
        renormalizedVertexBBFChannel t.family C i.1.val i.2.val
    let atom (o : A) (i : I) :=
      hmsosSampledShell_seedWindingTaylorHistory Γ D g H V δ₀ τ j ρ cg t i (Subtype.val ∘ e) o
    let principal (o : A) (i : I) (z : Z) := atom o i .principal z ⟨0, rfl, fun _ _ => rfl⟩
    let long (o : A) (i : I) (z : Z × Image o) := atom o i .long z.1 z.2
    ∀ (y : Y) (o : A) (i : I), keep y →
      let α := Prod.fst ∘ F y
      let x := Prod.snd ∘ F y
      let X := {z : Fin (q + q + n) → ℤ × ℤ // ∀ l, (z l : Q[Γ]) = x l}
      let lift (z : X) : Z := fun l => (α l, z.val l)
      Summable (fun z : X => ‖planar o i (lift z)‖) ∧
      Summable (fun z : X => ‖principal o i (lift z)‖) ∧
      Summable (fun z : X × Image o => ‖long o i (lift z.1, z.2)‖) ∧
      measured y o i - (∑' z : X, planar o i (lift z)) =
        (∑' z : X, principal o i (lift z)) + ∑' z : X × Image o, long o i (lift z.1, z.2) := by
  intro τ s U χ gauge hs hU hGauge hRadius hShell chart P
    r m p e u t role q n Y Z L F keep A I c labels pins Image
    child value G measured planar atom principal long y o i hy α x X lift
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p θ hθ
  have hMask := (hmsosSampledShell_vacuumOccurrenceWords_mask t y).mp hy
  let pivot (k : Fin (r + 1)) : Fin (t.family.words k).length :=
    ⟨0, by rw [t.length]; exact Nat.succ_pos _⟩
  have hEx (k : Fin (r + 1)) :
      ∃ b : ℤ × ℤ, (b : Q[Γ]) = x ((t.family.words k).get (pivot k)) :=
    Quotient.exists_rep _
  choose b hb using hEx
  have hCount (k : Fin (r + 1)) :
      Fintype.card {l : Fin (m + 1) // o l = k} = 0 ↔ k ∉ pins o := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun h hk => by
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hk
      exact h.false ⟨l, hl⟩,
      fun hn => ⟨fun l => hn (Finset.mem_image.mpr ⟨l.val, Finset.mem_univ _, l.property⟩)⟩⟩
  have hChild (k : Fin (r + 1)) :=
    hmsosSampledShell_seedMeasuredEndpointLift D g H V δ₀ h0 j
      (fun l => e (labels o k l).val) Γ θ hθ (p.1 k) (t.length k)
      (fun l => F y ((t.family.words k).get l)) (t.mask k) (hMask k)
      (pivot k) (b k) (hb k) κ ρ hκ hρ hMarked hs hU hGauge
  let packed (k : Fin (r + 1)) : HmsosSampledShellAbsoluteWord Γ d :=
    ⟨p.1 k, (fun l => F y ((t.family.words k).get l)) ∘ Fin.cast (t.length k).symm⟩
  have hPack (k : Fin (r + 1)) : packed k = ⟨p.1 k, y k⟩ := by
    apply congrArg (Sigma.mk (p.1 k))
    funext l
    have hRead := hmsosSampledShell_vacuumOccurrenceWords_child t y k
      (Fin.cast (t.length k).symm l)
    exact hRead.trans (congrArg (y k) (Fin.ext rfl))
  obtain ⟨hBlack, hWhite⟩ := hmsosSampledShell_vacuumOccurrenceWords_fastParity p y hy
  let X₀ (k : Fin (r + 1)) := {z : Fin (t.family.words k).length → ℤ × ℤ //
    (∀ l, (z l : Q[Γ]) = x ((t.family.words k).get l)) ∧
      (k ∉ pins o → z (pivot k) = b k)}
  have hEnds (k) :
      Summable (fun z : X₀ k => ‖child o k (fun l => α ((t.family.words k).get l)) z.val‖) ∧
      HasSum (fun z : X₀ k => child o k (fun l => α ((t.family.words k).get l)) z.val)
        (value y o k) := by
    have hh := hChild k
    let Y₀ := {z : Fin (t.family.words k).length → ℤ × ℤ //
      (∀ l, (z l : Q[Γ]) = x ((t.family.words k).get l)) ∧
        (Fintype.card {l : Fin (m + 1) // o l = k} = 0 → z (pivot k) = b k)}
    let E' : X₀ k ≃ Y₀ :=
      ⟨fun z => ⟨z.val, z.property.1, fun hz => z.property.2 ((hCount k).mp hz)⟩,
        fun z => ⟨z.val, z.property.1, fun h => z.property.2 ((hCount k).mpr h)⟩,
        fun _ => rfl, fun _ => rfl⟩
    let f (z : Y₀) := child o k (fun l => α ((t.family.words k).get l)) z.val
    let evaluate (w : HmsosSampledShellAbsoluteWord Γ d) :=
      coefficientRgSourceTaylorReadout (fun a =>
        (hmsosSampledFiniteMixedWeight Γ s ρ w : ℂ) *
          (hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s chart 0 (false, w) +
            P a w)) (fun l => e (labels o k l).val)
    have hsummed : HasSum f (evaluate (packed k)) := hh.2.2
    rw [hPack] at hsummed
    exact ⟨E'.summable_iff.mpr hh.2.1, E'.hasSum_iff.mpr hsummed⟩
  have hTr (k : Fin (r + 1)) (hk : k ∉ pins o)
      (z : Fin (t.family.words k).length → ℤ × ℤ) (b₀ : ℤ × ℤ) :
      child o k (fun l => α ((t.family.words k).get l)) (fun l => z l + b₀) =
        child o k (fun l => α ((t.family.words k).get l)) z :=
    (hChild k).1 ((hCount k).mpr hk) z b₀
  obtain ⟨hp, hr, hl, hh⟩ := hmsosSampledShell_seedWindingAllocation_split_of_childLifts
    Γ D g H V δ₀ τ hτ j kShell c₁ cΓ ρ cg hRadius hShell hcost hc t i
    (Subtype.val ∘ e) o α x hBlack hWhite pivot b hb (value y o) hTr
    (fun k => (hEnds k).1) (fun k => (hEnds k).2)
  have hQ : (fun l => (α l, x l)) = F y := funext fun l => Prod.eta _
  simp only [measured, ite_eq_left hy]
  rw [← hQ]
  exact ⟨hp, hr, hl, hh⟩

/-- Seed version of `HmsosFiniteSourceCertificate.vacuumCoefficientChartFibreAt`: on one
complete quotient word, the measured coefficient has the signed native, principal and
long lift decomposition, given the marked-allocation reserve. -/
theorem hmsosSampledShell_seedCoefficientChartFibre
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (H : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    (δ₀ : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h0 : ∀ E, δ₀ E 0 = fun _ _ _ => 0)
    (j d : ℕ) (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ kShell c₁ cΓ cg : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc : 0 < cg) (hcost : cΓ ≤ cg)
    (E : Finset CoefficientRgEdge) (hMarked : HmsosSampledSeedMarkedAllocationAt Γ D g H V δ₀ j E) :
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s := infraredScale D.shell j
    let U := sourceRGSourceFreeInput D g H V j
    let χ (a : JetLeg) := if a.1.val % 2 = 0 then (τ (infraredLabelFlavor a.1))⁻¹
      else τ (infraredLabelFlavor a.1)
    let gauge (k : ℕ) (a : Fin (k + 2) → JetLeg) (l : Fin (k + 1)) :=
      (χ (a l.succ)).compAddMonoidHom Γ.subtype
    ∀ (hs : 0 < s) (hU : U.FiniteAt κ ρ s) (hGauge : ∀ k a l z, ‖gauge k a l z‖ = 1),
    jetWickAdaptedRadius D j < Real.pi → SourceRGShellBounds D j kShell c₁ cΓ (g j) →
    let chart := U.periodizedChart Γ gauge hGauge κ ρ s hκ hρ hs hU
    let P (A : CoefficientRgFiniteSource E) (q : HmsosSampledShellAbsoluteWord Γ d) :=
      hmsosSampledShell_seedSiteWord Γ D g H V δ₀ τ j A q
    ∀ (r m : ℕ) (p : HmsosSampledShellVacuumRetainedIndex d (r + 1)) (e : Fin (m + 1) → E),
    let u := finiteVolumeJetBBFUnitPairing Γ τ (g j) s (cg * s)
    let t := hmsosSampledShell_vacuumRetainedDatum (Nat.succ_pos r) p
    let role := jetKernelOneStepInputRole t.selection
      (fun i l => jetKernelOneStepColorRepresentative (t.color i l))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let Y := (i : Fin (r + 1)) → Fin (2 * ((p.1 i).val + 1)) → JetLeg × Q[Γ]
    let Z := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let L := Fin (q + q + n) → JetLeg × Q[Γ]
    let F : Y ≃ L := hmsosSampledShell_vacuumOccurrenceWords t (JetLeg × Q[Γ])
    let quotient (z : Z) : L := fun l => ((z l).1, ((z l).2 : Q[Γ]))
    let project (z : Z) : Y := F.symm (quotient z)
    let keep (y : Y) := ∀ i l, decide ((y i l).1.1.val % 2 = 0) = p.2.val i l
    let A := Fin (m + 1) → Fin (r + 1)
    let I := JetKernelOneStepWickHistories t.family.blackVertex t.family.whiteVertex
    let c := ((r + 1).factorial : ℂ)⁻¹ * ((cg : ℂ) / (ρ : ℂ) ^ 2) ^ q
    let labels (o : A) (i : Fin (r + 1)) := (Fintype.equivFin {l : Fin (m + 1) // o l = i}).symm
    let pins (o : A) := Finset.univ.image o
    let Image (o : A) := {d : Fin (r + 1) → Γ // d (o 0) = 0 ∧ ∀ i ∉ pins o, d i = 0}
    let child (o : A) (i : Fin (r + 1)) :=
      hmsosSampledShell_planarVacuumChild τ ρ s
        (fun a x => sourceRGSeedMixedRunningChild D g H V δ₀ j (t.mask i) a x
          (fun l => (e (labels o i l).val).val))
    let value (y : Y) (o : A) (i : Fin (r + 1)) :=
      coefficientRgSourceTaylorReadout (fun a =>
        (hmsosSampledFiniteMixedWeight Γ s ρ ⟨p.1 i, y i⟩ : ℂ) *
          (hmsosSampledShell_completeInputCoefficient Γ τ κ ρ s chart 0 (false, ⟨p.1 i, y i⟩) +
            P a ⟨p.1 i, y i⟩)) (fun l => e (labels o i l).val)
    let G := fun l v : JetLeg × (ℤ × ℤ) => τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
      jetKernelOneStepUnitPairing s cg (sourceRGShellPairing D (g j)).value l v
    let measured (y : Y) (o : A) (i : I) :=
      if keep y then
        let C := jetKernelOneStepCovariance u (F y ∘ Fin.castAdd n)
        (c * ∏ l, value y o l) * renormalizedVertexBBFChannel t.family C i.1.val i.2.val
      else 0
    let planar (o : A) (i : I) (z : Z) :=
      let C := jetKernelOneStepCovariance G (z ∘ Fin.castAdd n)
      (c * ∏ k, child o k (fun l => (z ((t.family.words k).get l)).1)
        (fun l => (z ((t.family.words k).get l)).2)) *
        renormalizedVertexBBFChannel t.family C i.1.val i.2.val
    let atom (o : A) (i : I) :=
      hmsosSampledShell_seedWindingTaylorHistory Γ D g H V δ₀ τ j ρ cg t i (Subtype.val ∘ e) o
    let principal (o : A) (i : I) (z : Z) := atom o i .principal z ⟨0, rfl, fun _ _ => rfl⟩
    let long (o : A) (i : I) (z : Z × Image o) := atom o i .long z.1 z.2
    ∀ (y : Y) (o : A) (i : I),
      let X := {z // project z = y}
      Summable (fun z : X => ‖planar o i z.val‖) ∧
      Summable (fun z : X => ‖principal o i z.val‖) ∧
      Summable (fun z : X × Image o => ‖long o i (z.1.val, z.2)‖) ∧
      measured y o i - (∑' z : X, planar o i z.val) =
        (∑' z : X, principal o i z.val) + ∑' z : X × Image o, long o i (z.1.val, z.2) := by
  intro τ s U χ gauge hs hU hGauge hRadius hShell chart P
    r m p e u t role q n Y Z L F quotient project keep A I c labels pins Image
    child value G measured planar atom principal long y o i X
  let α := Prod.fst ∘ F y
  let x := Prod.snd ∘ F y
  let B := {z : Fin (q + q + n) → ℤ × ℤ // ∀ l, (z l : Q[Γ]) = x l}
  have hπ (z : X) : quotient z.val = F y :=
    (F.apply_symm_apply (quotient z.val)).symm.trans (congrArg F z.property)
  have hback (z : B) : project (fun l => (α l, z.val l)) = y := by
    have hz : quotient (fun l => (α l, z.val l)) = F y :=
      funext fun l => Prod.ext rfl (z.property l)
    exact (congrArg F.symm hz).trans (F.symm_apply_apply y)
  let E₁ : X ≃ B :=
    { toFun := fun z => ⟨Prod.snd ∘ z.val, fun l => congrArg (fun w : L => (w l).2) (hπ z)⟩
      invFun := fun z => ⟨fun l => (α l, z.val l), hback z⟩
      left_inv := fun z => Subtype.ext (funext fun l =>
        Prod.ext (congrArg (fun w : L => (w l).1) (hπ z)).symm rfl)
      right_inv := fun z => rfl }
  have hWord (z : X) : z.val = fun l => (α l, (E₁ z).val l) :=
    funext fun l => Prod.ext (congrArg (fun w : L => (w l).1) (hπ z)) rfl
  by_cases hy : keep y
  · have hLocal :=
      seedCoefficientChartFibre_compatible D g H V δ₀ h0 j d Γ θ hθ
        κ ρ kShell c₁ cΓ cg hκ hρ hc hcost E hMarked hs hU hGauge hRadius hShell r m p e y o i hy
    exact seedCoefficient_fibreTransport E₁ Subtype.val (fun z l => (α l, z.val l))
      hWord (measured y o i) (planar o i) (principal o i) (long o i) hLocal
  · have hBad : ¬ ∀ k, t.mask k (fun l => α ((t.family.words k).get l)) :=
      fun hm => hy ((hmsosSampledShell_vacuumOccurrenceWords_mask t y).mpr hm)
    obtain ⟨k, hk⟩ := not_forall.mp hBad
    have hBadWord (z : X) : ¬ t.mask k (fun l => (z.val ((t.family.words k).get l)).1) := by
      rw [hWord z]
      exact hk
    have hZeroP (z : X) : planar o i z.val = 0 := by
      unfold planar
      rw [Finset.prod_eq_zero (Finset.mem_univ k)]
      · rw [mul_zero, zero_mul]
      · simp only [child, hmsosSampledShell_planarVacuumChild, sourceRGSeedMixedRunningChild,
          ite_eq_right (hBadWord z), mul_zero]
    have hZeroR (z : X) : principal o i z.val = 0 := by
      unfold principal atom hmsosSampledShell_seedWindingTaylorHistory
      dsimp only
      rw [Finset.prod_eq_zero (Finset.mem_univ k)]
      · rw [mul_zero, zero_mul]
      · simp only [hmsosSampledShell_planarVacuumChild, sourceRGSeedMixedRunningChild,
          ite_eq_right (hBadWord z), mul_zero]
    have hZeroL (z : X × Image o) : long o i (z.1.val, z.2) = 0 := by
      unfold long atom hmsosSampledShell_seedWindingTaylorHistory
      dsimp only
      split
      · rw [Finset.prod_eq_zero (Finset.mem_univ k)]
        · rw [mul_zero, zero_mul]
        · simp only [hmsosSampledShell_planarVacuumChild, sourceRGSeedMixedRunningChild,
            ite_eq_right (hBadWord z.1), mul_zero]
      · rfl
    simp only [measured, ite_eq_right hy, hZeroP, hZeroR, hZeroL, norm_zero, summable_zero,
      tsum_zero, sub_zero, add_zero, and_self]

end TiltedIsing.Impl.RG

