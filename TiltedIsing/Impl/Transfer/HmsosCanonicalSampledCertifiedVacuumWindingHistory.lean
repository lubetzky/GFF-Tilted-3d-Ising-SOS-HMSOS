-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumWindingNormalization
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledCertifiedWindingInputs
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledCertifiedWindingPoint
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingHistoryMass
import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellWindingNormalization
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedWinding
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCertifiedImageBudget
import TiltedIsing.Impl.Transfer.LastModeMovingPeriodGeometry
import Mathlib.Tactic

/-! # Certified scalar winding masses at one history and source allocation -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG MeasureTheory
open scoped Classical ENNReal InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The field-free retained atom has the same two line costs as the
positive-degree comparison. The rescaled profiles keep every allocated
source coordinate and the zero external degree is used in restoring
the engineering normalization (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem HmsosFiniteSourceCertificate.vacuumWindingHistoryMassAt
    {K : Set (ℝ × ℝ)} {hK : CompactPositiveSlopes K} {W : CoefficientRgCompactLiquidWeightSet}
    {B : HmsosCanonicalPhysicalBulkFamily K hK W} (h : HmsosFiniteSourceCertificate B) :
    let C := h.data
    let κ := C.seedWeight.val / 2
    let cg := max C.data.C.cΓ C.wideCalc.cΓ
    let Λ := C.wideCalc.c₁ / cg
    ∃ βWind c₀ L₀ : ℝ, 0 < c₀ ∧ 0 < L₀ ∧
    ∃ N₀ : Finset CoefficientRgEdge → ℕ,
    ∀ (β : ℝ) (hlarge : B.β₀ ≤ β), βWind ≤ β →
    ∀ (hβ : β ∈ ((FH K hK).slice β).betaRange)
      (ξ : ℝ × ℝ) (hξ : ξ ∈ (FH K hK).parameterRange) (v : LiquidHoneycombWeights)
      (hv : v ∈ W.weights),
    let Q := B.bulk β hlarge hβ ξ hξ v hv
    letI := Q.ord
    let D := Q.cutoff
    let g := Q.matched.normalizedShells
    let H := Q.matched.prescribedHistory
    let V := Q.matched.initialInteraction
    ∀ (T : RGTorusShape), T ∈ ((FH K hK).slice β).tori →
    ∀ (y : Fin 3 → ℂ) (j : ℕ), C.data.lo.val ≤ (T.scale : ℝ) * infraredScale D.shell j →
    ∀ (E : Finset CoefficientRgEdge), N₀ E ≤ T.scale →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let s := infraredScale D.shell j
    let t := (5 / 4 : ℝ) * (Real.sqrt cg / C.reserve.ρ.val)
    ∃ factor : ℝ, 0 < factor ∧ dyadicWeight (3 / 4) j * factor ≤ 2 ∧
    let θ := s * ((C.widePoint.val / cg) * factor) / Λ
    ∀ {r m : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
      (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
      (e : Fin (m + 1) → E) (owner : Fin (m + 1) → Fin (r + 1))
      (part : HmsosSampledShellWindingPart),
    let f := fun i => d.degree i + 2
    let pins := Finset.univ.image owner
    let root := owner 0
    let Image := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let role := jetKernelOneStepInputRole d.selection
      (fun i k => jetKernelOneStepColorRepresentative (d.color i k))
    let q := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let X := Fin (q + q + n) → JetLeg × (ℤ × ℤ)
    let atom := hmsosSampledShell_vacuumWindingTaylorHistory Γ D g H V Q.kernel τ j
      C.data.C.ρ cg d h (Subtype.val ∘ e) owner
    let cell := match part with
      | .principal => ∑' z : X, atom .principal z ⟨0, rfl, fun _ _ => rfl⟩
      | .long => ∑' z : X × Image, atom .long z.1 z.2
    let label (i : Fin (r + 1)) := (Fintype.equivFin {j : Fin (m + 1) // owner j = i}).symm
    let tuple (i : Fin (r + 1)) (k : Fin (Fintype.card {j : Fin (m + 1) // owner j = i})) :=
      (e (label i k).val).val
    let cap (i : Fin (r + 1)) :=
      let mask := jetKernelOneStepWordColorMask (d.color i)
      let U := sourceRGSourceFreeInput D g H V j
      let k := C.reserve.κ.val
      if i ∈ pins then
        (∑' z, sourceRGMixedRunningFixedMarkRow D g H V Q.kernel j k mask (tuple i) z) /
          ((f i).factorial : ℝ)
      else (U.maskedDegreeNorm k s (d.degree i) mask).toReal
    let A (i : Fin (r + 1)) := (if i ∈ pins then s⁻¹ else (s ^ 2)⁻¹) *
      C.reserve.ρ.val ^ (f i) * (Real.sqrt s) ^ (f i) * cap i
    ‖cell‖ ≤
        (L₀ * Real.exp (-c₀ * Real.sqrt ((T.scale : ℝ) * s)) * s) *
          (Λ ^ r / ((r + 1).factorial : ℝ)) *
          (∏ i, t ^ (f i)) *
          θ ^ (pins.card - 1) * ∏ i, A i := by
  intro C κ cg Λ
  let shape := max 1 ((FH K hK).slice 0).shapeConstant
  let b := (4 * shape)⁻¹
  have hshape₀ : 0 < shape := zero_lt_one.trans_le (le_max_left _ _)
  have hb : 0 < b := inv_pos.mpr (by positivity)
  have hb₁ : b ≤ 1 := inv_le_one_of_one_le₀ (by
    dsimp only [shape]
    have := le_max_left (1 : ℝ) ((FH K hK).slice 0).shapeConstant
    linarith)
  have hκ : 0 < κ := half_pos C.seedWeight.property
  obtain ⟨I, hI, hGeom⟩ := h.windingGeometryAt
  obtain ⟨Kp, c, hKp, hc, hcκ, hPrincipal⟩ :=
    hmsosSampledShell_principalLiftHistoryMass_le_of_childProfiles κ I b C.data.lo.val
      hκ hI hb hb₁ C.data.lo.property
  obtain ⟨Nimage, Lim, aImage, hNimage, hLim, _, hImage⟩ := h.windingImagePointAt
  obtain ⟨βInput, hInput⟩ := h.windingInputBudgetsAt
  let c₀ := c * Real.sqrt (b / (4 * Real.sqrt 2))
  let L₀ := max (250 * (Kp * C.wideCalc.c₁ / cg)) 2
  have hL₀ : 0 < L₀ := (by norm_num : (0 : ℝ) < 2).trans_le (le_max_right _ _)
  have hc₀ : 0 < c₀ := mul_pos hc (Real.sqrt_pos.mpr (div_pos hb (by positivity)))
  let spatial (E : Finset CoefficientRgEdge) := hmsosSampledShell_sourcePositions_close_of_size b hb E
  let N₀ (E : Finset CoefficientRgEdge) := max ⌈Nimage⌉₊ (spatial E).choose
  refine ⟨βInput, c₀, L₀, hc₀, hL₀, N₀, ?_⟩
  intro β hlarge ht hβ ξ hξ v hv Q
  let _ := Q.ord
  intro D g H V T hT y j hFloor E hN Γ τ s t
  have hs : 0 < s := div_pos D.shell.dStar.property (pow_pos zero_lt_two j)
  have hNsize : Nimage ≤ (T.scale : ℝ) :=
    (Nat.le_ceil _).trans (by
      exact_mod_cast ((le_max_left _ ((spatial E).choose)).trans hN))
  have hN₀ : 0 < (T.scale : ℝ) := hNimage.trans_le hNsize
  have hClose := (spatial E).choose_spec (T.scale : ℝ)
    (by exact_mod_cast ((le_max_right (⌈Nimage⌉₊) _).trans hN))
  let tw := (torusFirstStepOrientationCharacter y)⁻¹
  have hTw (x : ℤ × ℤ) : ‖tw x‖ = 1 := by
    simp only [tw, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hτ (i : Fin 2) (x : ℤ × ℤ) : ‖τ i x‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p tw hTw i x
  have hκc : κ + c ≤ C.seedWeight.val := by
    change κ + c ≤ C.seedWeight.val
    dsimp only [κ] at hcκ ⊢
    linarith only [hcκ]
  let factor := 1 + Lim * Real.exp (-(aImage / 2) * Real.sqrt (s * (b * (T.scale : ℝ) / 2)))
  have hFactor : 0 < factor := by
    dsimp only [factor]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hLim.le (Real.exp_nonneg _))
  have hLine := hImage β hlarge hβ ξ hξ v hv T hT hNsize tw hTw j hFloor κ c hκ.le hc.le hκc
  obtain ⟨hcg, hpoint₀, hpack, hκShell, hcShell, hwide, hPoint, hImagePoint⟩ := hLine
  let point := (C.widePoint.val / cg) * factor
  refine ⟨factor, hFactor, hpack, ?_⟩
  intro θ r m d hist e owner part f pins root Image role q n X atom cell label tuple cap A
  have hRoot : root ∈ pins := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  let count (i : Fin (r + 1)) := Fintype.card {j : Fin (m + 1) // owner j = i}
  have hCount (i : Fin (r + 1)) : count i ≠ 0 ↔ i ∈ pins := by
    rw [← Nat.pos_iff_ne_zero, Fintype.card_pos_iff]
    constructor
    · rintro ⟨⟨j, hj⟩⟩
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    · intro hi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
      exact ⟨⟨j, hj⟩⟩
  have hCount₁ (i : Fin (r + 1)) (hi : i ∈ pins) : 0 < count i :=
    Nat.pos_of_ne_zero ((hCount i).2 hi)
  have hCount₀ (i : Fin (r + 1)) (hi : i ∉ pins) : count i = 0 :=
    not_not.mp (mt (hCount i).mp hi)
  let src (i : Fin (r + 1)) (l : Fin (count i)) := selectedPatchFourierCoord (tuple i l).1
  have hSources (v : Fin (r + 1)) (_ : v ∈ pins) (k : Fin (count v)) (l : Fin (count root)) :
      ‖rgIntegerDisplacement (src v k - src root l)‖ ≤ b * (T.scale : ℝ) / (2 * Real.sqrt 2) :=
    hClose (e (label v k).val) (e (label root l).val)
  let pivot (i : Fin (r + 1)) : Fin (d.family.words i).length := ⟨0, by
    rw [d.length i]
    omega⟩
  let U (i : Fin (r + 1)) :=
    hmsosSampledShell_windingRescaledChild D g H V Q.kernel j τ (d.mask i) (tuple i)
  have hOrdTranslate (i : Fin (r + 1)) (hi : i ∉ pins) (α x z) :
      U i α (fun j => x j + z) = U i α x := by
    have h (m : ℕ) (hm : m = 0) (e : Fin m → CoefficientRgEdge) :
        hmsosSampledShell_windingRescaledChild D g H V Q.kernel j τ (d.mask i) e
            α (fun j => x j + z) =
          hmsosSampledShell_windingRescaledChild D g H V Q.kernel j τ (d.mask i) e α x := by
      subst m
      have he : e = (Fin.elim0 : Fin 0 → CoefficientRgEdge) := Subsingleton.elim _ _
      subst e
      exact hmsosSampledShell_windingRescaledChild_empty_translate D g H V Q.kernel j tw (d.mask i) α x z
    exact h (count i) (hCount₀ i hi) (tuple i)
  have hκwide : κ + c ≤ C.reserve.κ.val :=
    C.reserve_winding _ _ ((half_le_self C.seedWeight.property.le).trans C.seedWeight_le) hcκ
  let R (i : Fin (r + 1)) :=
    {z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
  let profile (i : Fin (r + 1)) (z : R i) :=
    hmsosSampledShell_windingChildProfile (κ + c) s (src i) (U i) z.val
  let mass (i : Fin (r + 1)) (z : R i) :=
    if i ∈ pins then ∑' x, profile i z x else profile i z 0
  obtain ⟨hU, hInputs⟩ := hInput β hlarge ht hβ ξ hξ v hv j
  have hProfiles (i : Fin (r + 1)) :
      (i ∈ pins → ∀ z, Summable (profile i z)) ∧
      Summable (mass i) ∧
      (∑' z, mass i z) ≤ ((f i).factorial : ℝ) * cap i := by
    let ℓ := (d.family.words i).length
    let κWide := C.reserve.κ.val
    let colorMask := jetKernelOneStepWordColorMask (d.color i)
    have hl : ℓ = d.degree i + 2 := d.length i
    have hMask : (fun α => d.mask i (α ∘ Fin.cast hl)) = colorMask := by
      funext α
      unfold SourceRGVacuumColorDatum.mask colorMask jetKernelOneStepWordColorMask
      exact propext ((Fin.castOrderIso hl).toEquiv.forall_congr (fun _ => Iff.rfl))
    have hSumm (hh : count i ≠ 0) : Summable
        (sourceRGMixedRunningFixedMarkRow D g H V Q.kernel j κWide (d.mask i) (tuple i)) := by
      have hs := (hInputs (tuple i)).1 hh (d.degree i) colorMask
      have hTransport (n l : ℕ) (h : n = l)
          (mask : (Fin n → JetLeg) → Prop) (m : ℕ) (e : Fin m → CoefficientRgEdge) :
          Summable (sourceRGMixedRunningFixedMarkRow D g H V Q.kernel j κWide mask e) ↔
            Summable (sourceRGMixedRunningFixedMarkRow D g H V Q.kernel j κWide
              (fun α => mask (α ∘ Fin.cast h)) e) := by
        subst l
        rfl
      exact (hTransport _ _ hl (d.mask i) _ (tuple i)).mpr (hMask.symm ▸ hs)
    have hS := hmsosSampledShell_windingChildProfile_le_of_wordBudgets D g H V Q.kernel j
      (d.degree i) τ hτ hκwide C.reserve.κ.property.le C.reserve.ρ.property hU hl (d.mask i) (tuple i)
      (pivot i) hSumm
    have hMassEq (z : R i) :
        mass i z = (if count i = 0 then profile i z 0 else ∑' x, profile i z x) := by
      by_cases hi : i ∈ pins
      · simp only [mass, ite_eq_left hi, ite_eq_right ((hCount i).2 hi)]
      · simp only [mass, ite_eq_right hi, ite_eq_left (hCount₀ i hi)]
    have hSum : Summable (mass i) := hS.2.1.congr fun z => (hMassEq z).symm
    refine ⟨fun hi => hS.1 ((hCount i).2 hi), hSum, ?_⟩
    rw [tsum_congr hMassEq]
    by_cases hi : i ∈ pins
    · have hm := (hCount i).2 hi
      have hBound := hS.2.2
      dsimp only [count] at hm
      dsimp only [count] at hBound ⊢
      simp only [ite_eq_right hm] at hBound ⊢
      refine hBound.trans_eq ?_
      have hTransport (n l : ℕ) (hh : n = l)
          (mask : (Fin n → JetLeg) → Prop) (m : ℕ) (e : Fin m → CoefficientRgEdge) :
          (∑' z, sourceRGMixedRunningFixedMarkRow D g H V Q.kernel j κWide mask e z) =
            ∑' z, sourceRGMixedRunningFixedMarkRow D g H V Q.kernel j κWide
              (fun α => mask (α ∘ Fin.cast hh)) e z := by
        subst l
        rfl
      rw [hTransport _ _ hl (d.mask i) _ (tuple i), hMask]
      dsimp only [cap]
      rw [ite_eq_left hi, mul_div_cancel₀ _ (by positivity)]
    · have hm := hCount₀ i hi
      dsimp only [count] at hm
      simpa only [ite_eq_left hm, cap, ite_eq_right hi, hMask, colorMask, count, s, f] using hS.2.2
  let M (i : Fin (r + 1)) := ∑' z, mass i z
  have hM (i : Fin (r + 1)) : M i ≤ ((f i).factorial : ℝ) * cap i := (hProfiles i).2.2
  have hM₀ (i : Fin (r + 1)) : 0 ≤ M i := by
    apply tsum_nonneg
    intro z
    dsimp only [mass, profile, hmsosSampledShell_windingChildProfile, jetPositionWeight]
    split_ifs <;> positivity
  obtain ⟨hInv, hMargin⟩ := hGeom β hlarge hβ ξ hξ v hv
  let period := lastMode_shellPeriodBasis T
  have hTshape : rgTorusShapeNorm T ≤ ((FH K hK).slice β).shapeConstant :=
    ((FH K hK).slice β).bounded_shape T hT
  have hPeriod (u : ℝ × ℝ) : b * (T.scale : ℝ) * momentumNorm u ≤ momentumNorm (period.linear u) :=
    lastMode_shellPeriodBasis_lower T hshape₀ (hTshape.trans (le_max_right _ _)) u
  have hD : (C.atFrame β hlarge hβ ξ hξ v hv).2.choose.chart = D :=
    (C.atFrame β hlarge hβ ξ hξ v hv).2.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hQGram := h.wideQuotientGramAt.2.2.2.2.2 β hlarge hβ ξ hξ v hv T hTshape tw hTw
  simp only [hD] at hQGram
  obtain ⟨AX, AY, hGram, hAX, hAY⟩ := hQGram j hFloor j le_rfl
  let normal (z : X × Image) :=
    ‖hmsosSampledShell_vacuumNormalizedHistory Γ D g H V Q.kernel τ j cg
      d hist (Subtype.val ∘ e) owner part z.1 z.2‖
  let ε := L₀ * Real.exp (-c₀ * Real.sqrt ((T.scale : ℝ) * s))
  let Rdegree : ℝ := (4 / 5 : ℝ) ^ (∑ i, f i)
  have hDegree : (∑ i, f i) = q + q + n := d.sum_degree_eq.trans (by rw [show n = 0 from d.vacuum, add_zero])
  have hDegree₀ : 0 < Rdegree := pow_pos (by norm_num) _
  have hDegree₁ : Rdegree ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hSignedRate : -c * Real.sqrt (s * (b * (T.scale : ℝ) / (4 * Real.sqrt 2))) =
      -c₀ * Real.sqrt ((T.scale : ℝ) * s) := by
    rw [show s * (b * (T.scale : ℝ) / (4 * Real.sqrt 2)) =
      (b / (4 * Real.sqrt 2)) * ((T.scale : ℝ) * s) by ring, Real.sqrt_mul (by positivity)]
    dsimp only [c₀]
    ring
  let lines := (point ^ (pins.card - 1) * Λ ^ (r - (pins.card - 1))) *
    (s ^ 2) ^ (pins.card - 1)
  have hΛ : 0 < Λ := div_pos C.wideCalc.c₁_pos hcg
  have hLines : 0 ≤ lines := by dsimp only [lines]; positivity
  let δ₀ : Image := ⟨0, rfl, fun _ _ => rfl⟩
  let carrierWeight (x : Fin n → Q[Γ]) := finiteVolumeJetBBFPositionWeight Γ κ s x
  have hWeight (x : Fin n → Q[Γ]) : carrierWeight x = 1 := by
    have h0 : n = 0 := d.vacuum
    haveI : IsEmpty (Fin n) := by rw [h0]; infer_instance
    simp [carrierWeight, finiteVolumeJetBBFPositionWeight, finiteVolumeJetDiameter]
  have hBoth : Summable normal ∧ Rdegree * (s ^ 2) ^ r * (∑' z, normal z) ≤
      ε * (lines * ∏ i, M i) := by
    cases part with
    | principal =>
      let base (z : X) := ‖hmsosSampledShell_vacuumNormalizedHistory Γ D g H V Q.kernel τ j cg
        d hist (Subtype.val ∘ e) owner .principal z δ₀‖
      have hBase (z : X × Image) : normal z = if z.2 = δ₀ then base z.1 else 0 := by
        by_cases hd : z.2 = δ₀
        · simp only [normal, base, hd, ite_true]
        · have hz : z.2.val ≠ 0 := fun hz => hd (Subtype.ext hz)
          simp only [normal, hmsosSampledShell_vacuumNormalizedHistory,
            ite_eq_right hz, norm_zero, ite_eq_right hd]
      have hP := hPrincipal D hInv Γ period T.scale hN₀ hPeriod τ hτ j C.wideCalc.c₁ C.wideCalc.cΓ
        cg point (g j) (hMargin j) hκShell hwide hcg (le_max_right _ _) hpoint₀ hFloor AX AY
        hGram hAX hAY (fun l m z => by
          simpa only [finiteVolumeBBFLiftedUnitPairing, sub_zero] using hPoint l m z) d.family hist pivot pins root hRoot count src U hCount₀
        (fun i hi α x z => congrArg norm (hOrdTranslate i hi α x z))
        (fun i z => (hProfiles i.val).1 i.property z) (fun i => (hProfiles i).2.1)
      have hP' : Summable (fun z : X => Rdegree * base z) ∧
          (s ^ 2) ^ r * (∑' z : X, Rdegree * base z) ≤ ε * (∏ i, M i) * lines := by
        dsimp only [ε]
        rw [← hSignedRate]
        have hWeight' (x : Fin n → Q[Γ]) : finiteVolumeJetBBFPositionWeight Γ κ s x = 1 := hWeight x
        simpa only [base, hmsosSampledShell_vacuumNormalizedHistory, δ₀, ite_true, hWeight',
          Subtype.coe_mk, Pi.zero_apply, ZeroMemClass.coe_zero, sub_zero, Rdegree, hDegree,
          U, tuple, label, count, X, Image, pins, root, s, lines, L₀, mul_assoc, Λ, M,
          mass, profile, R, Function.comp_apply, mul_one] using hP
      have hS : Summable base := (summable_mul_left_iff hDegree₀.ne').mp hP'.1
      let Set₀ : Set (X × Image) := {v | v.2 = δ₀}
      let eqv : X ≃ Set₀ :=
        ⟨fun z => ⟨(z, δ₀), rfl⟩, fun z => z.val.1, fun _ => rfl,
          fun z => Subtype.ext (Prod.ext rfl z.property.symm)⟩
      have hS' : Summable (fun z : Set₀ => normal z.val) :=
        eqv.summable_iff.mp (by simpa only [eqv, base, Equiv.coe_fn_mk, Function.comp_def] using (show Summable (fun z : X => normal (z, δ₀)) from hS))
      have hSupport : Function.support normal ⊆ Set₀ := by
        intro z hz
        by_contra hne
        exact hz (by rw [hBase, ite_eq_right (show z.2 ≠ δ₀ from hne)])
      have hFull : Summable normal := by
        have hInd := (summable_subtype_iff_indicator (s := Set₀) (f := normal)).mp hS'
        refine hInd.congr (fun z => ?_)
        by_cases hz : z ∈ Set₀
        · exact Set.indicator_of_mem hz _
        · rw [Set.indicator_of_notMem hz, hBase, ite_eq_right (show z.2 ≠ δ₀ from hz)]
      have hTotal : (∑' z, normal z) = ∑' z : X, base z := by
        rw [← tsum_subtype_eq_of_support_subset hSupport]
        exact (eqv.tsum_eq (fun z : Set₀ => normal z.val)).symm
      refine ⟨hFull, ?_⟩
      rw [hTotal]
      rw [tsum_mul_left] at hP'
      convert hP'.2 using 1 <;> ring
    | long =>
      have hL := hmsosSampledShell_longLiftHistoryMass_le_of_childProfiles Γ period hb.le hN₀.le
        hκ.le hc.le hPeriod D j C.wideCalc.c₁ C.wideCalc.cΓ cg point hcg hpoint₀ τ hτ (g j)
        hcShell hwide hImagePoint d.family hist pivot pins root hRoot count src hCount₁ hCount₀ hSources
        AX AY hAX hAY hGram U hOrdTranslate
        (fun i z => (hProfiles i.val).1 i.property z) (fun i => (hProfiles i).2.1)
      have hIf (p : Prop) [Decidable p] (a : ℂ) :
          ‖(if p then a else 0)‖ = if p then ‖a‖ else 0 := by
        by_cases hp : p <;> simp [hp]
      have hWeight' (x : Fin n → Q[Γ]) : finiteVolumeJetBBFPositionWeight Γ κ s x = 1 := hWeight x
      have hL' : Summable normal ∧ (s ^ 2) ^ r * (∑' z, normal z) ≤
          Real.exp (-c * Real.sqrt (s * (b * (T.scale : ℝ) / (2 * Real.sqrt 2)))) *
            (∏ i, M i) * lines := by
        simpa only [normal, hmsosSampledShell_vacuumNormalizedHistory, hIf, hWeight', one_mul,
          U, tuple, label, count, X, Image, pins, root, s, lines, Λ, mul_assoc, M, mass,
          profile, R, Function.comp_apply] using hL
      have hDist : s * (b * (T.scale : ℝ) / (4 * Real.sqrt 2)) ≤
          s * (b * (T.scale : ℝ) / (2 * Real.sqrt 2)) := by
        gcongr <;> norm_num
      have hExp : Real.exp (-c * Real.sqrt (s * (b * (T.scale : ℝ) / (2 * Real.sqrt 2)))) ≤ ε := by
        calc
          _ ≤ Real.exp (-c * Real.sqrt (s * (b * (T.scale : ℝ) / (4 * Real.sqrt 2)))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hDist) (neg_nonpos.mpr hc.le))
          _ ≤ ε := by
            dsimp only [ε]
            rw [hSignedRate]
            exact le_mul_of_one_le_left (Real.exp_nonneg _) ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))
      refine ⟨hL'.1, ?_⟩
      rw [mul_assoc]
      calc
        _ ≤ (s ^ 2) ^ r * (∑' z, normal z) :=
          mul_le_of_le_one_left (mul_nonneg (by positivity) (tsum_nonneg fun _ => norm_nonneg _)) hDegree₁
        _ ≤ _ := hL'.2
        _ ≤ _ := by
          rw [mul_assoc, mul_comm lines (∏ i, M i)]
          exact mul_le_mul_of_nonneg_right hExp (mul_nonneg (Finset.prod_nonneg fun i _ => hM₀ i) hLines)
  have hρ : 0 < C.data.C.ρ := zero_lt_one.trans_le C.data.C.rho_ge_one
  let F := ((cg * s) ^ q / ((r + 1).factorial : ℝ)) * ∏ i, ((f i).factorial : ℝ)⁻¹
  have hAtom (z δ) (hδ : part = .principal → δ.val = 0) :
      ‖atom part z δ‖ = F * normal (z, δ) :=
    hmsosSampledShell_vacuumWindingHistory_norm_eq Γ D g H V Q.kernel τ j hρ hcg
      d hist (Subtype.val ∘ e) owner part z δ hδ
  have hCell : ‖cell‖ ≤ F * ∑' z, normal z := by
    cases part with
    | principal =>
      have hInject : Function.Injective (fun z : X => (z, δ₀)) := fun _ _ he => congrArg Prod.fst he
      have hS : Summable (fun z : X => ‖atom .principal z δ₀‖) :=
        ((hBoth.1.comp_injective hInject).mul_left F).congr (fun z => (hAtom z δ₀ (fun _ => rfl)).symm)
      refine (norm_tsum_le_tsum_norm hS).trans ?_
      calc
        _ = F * ∑' z : X, normal (z, δ₀) := by simp only [hAtom _ δ₀ (fun _ => rfl), tsum_mul_left]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          ((hBoth.1.comp_injective hInject).tsum_le_tsum_of_inj _ hInject (fun z _ => (show 0 ≤ normal z from norm_nonneg _)) (fun _ => le_rfl) hBoth.1)
          (by dsimp only [F]; positivity)
    | long =>
      have he (z : X × Image) : ‖atom .long z.1 z.2‖ = F * normal z :=
        hAtom z.1 z.2 (fun h => HmsosSampledShellWindingPart.noConfusion h)
      have hS : Summable (fun z : X × Image => ‖atom .long z.1 z.2‖) :=
        (hBoth.1.mul_left F).congr (fun z => (he z).symm)
      refine (norm_tsum_le_tsum_norm hS).trans_eq ?_
      simp only [he, tsum_mul_left]
  have hDeg : (∑ i, f i) = q + q := d.sum_degree_eq
  have hf : (∑ i, f i) = 2 * q + 2 * 0 := hDeg.trans (by omega)
  have hq : r ≤ q := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (r + 1))))
      (f := fun _ => 2) (g := f) (fun i _ => Nat.le_add_left 2 (d.degree i))
    have hSum : (∑ _ : Fin (r + 1), (2 : ℕ)) = 2 * (r + 1) := by simp [Nat.mul_comm]
    rw [hSum, hDeg] at h
    omega
  let fact (i : Fin (r + 1)) := ((f i).factorial : ℝ)⁻¹
  have hHalf' := hmsosSampledShell_windingHalfScale_le_of_pointCosts (k := 0)
    f (fun _ => 0) hf (by simp) (fun _ => Nat.zero_le _) hq pins ⟨root, hRoot⟩
    (ρOut := C.data.C.ρ) hρ.le C.reserve.ρ.property hs hcg (ζ := 1) one_ne_zero hΛ
    M (∑' z, normal z) hBoth.2
  have hOne : (s / 2) ^ 2 * (s / 2) ^ (-(2 : ℝ)) = 1 := by
    rw [Real.rpow_neg (half_pos hs).le, Real.rpow_two]
    exact mul_inv_cancel₀ (pow_ne_zero _ (half_pos hs).ne')
  simp only [Nat.mul_zero, Nat.cast_zero, zero_div, zero_sub, pow_zero, norm_one, one_mul, mul_one,
    Nat.sub_zero, norm_inv, Complex.norm_natCast] at hHalf'
  rw [← mul_assoc ((s / 2) ^ 2), hOne, one_mul] at hHalf'
  have hNorm' : F * (∑' z, normal z) =
      (((r + 1).factorial : ℝ)⁻¹ * ((cg * s) ^ q * (∑' z, normal z))) * ∏ i, fact i := by
    dsimp only [F, fact]
    ring
  refine hCell.trans (hNorm'.trans_le ?_)
  refine (mul_le_mul_of_nonneg_right hHalf' (Finset.prod_nonneg fun i _ => by dsimp only [fact]; positivity)).trans ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  have hε : 0 ≤ ε := mul_nonneg hL₀.le (Real.exp_nonneg _)
  have ht₀ : 0 ≤ t := mul_nonneg (by norm_num)
    (div_nonneg (Real.sqrt_nonneg _) C.reserve.ρ.property.le)
  have hθ : 0 ≤ s * point / Λ := div_nonneg (mul_nonneg hs.le hpoint₀.le) hΛ.le
  have hPref : 0 ≤ (ε * s * (Λ ^ r / ((r + 1).factorial : ℝ)) * ∏ i, t ^ f i) *
      (s * point / Λ) ^ (pins.card - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε hs.le)
      (div_nonneg (pow_nonneg hΛ.le _) (by positivity)))
      (Finset.prod_nonneg fun _ _ => pow_nonneg ht₀ _)) (pow_nonneg hθ _)
  refine (mul_le_mul_of_nonneg_left ?_ hPref).trans_eq (by rfl)
  let coeff (i : Fin (r + 1)) :=
    (if i ∈ pins then s⁻¹ else (s ^ 2)⁻¹) * (C.reserve.ρ.val ^ f i * Real.sqrt s ^ f i)
  have hCoeff (i : Fin (r + 1)) : 0 ≤ coeff i := by
    unfold coeff
    exact mul_nonneg (by split_ifs <;> positivity)
      (mul_nonneg (pow_nonneg C.reserve.ρ.property.le _) (pow_nonneg (Real.sqrt_nonneg _) _))
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (mul_nonneg (hCoeff i) (hM₀ i))
      (by dsimp only [fact]; positivity)
  · intro i _
    calc
      (coeff i * M i) * fact i = coeff i * (M i / ((f i).factorial : ℝ)) := by
        dsimp only [fact]
        ring
      _ ≤ coeff i * cap i := mul_le_mul_of_nonneg_left
        ((div_le_iff₀ (show (0 : ℝ) < (f i).factorial by positivity)).mpr
          ((hM i).trans_eq (mul_comm _ _))) (hCoeff i)
      _ = A i := by dsimp only [coeff, A]; ring

end TiltedIsing.Impl.Transfer

end
