-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorStatements
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT2SourceTranslation
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import Mathlib.Tactic

/-! # Phased ordered coefficients and the finite reconstruction update -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Filter Dimers Grassmann Lozenge Weak51
open scoped Topology NNReal ENNReal

local instance physicalT3SuccessorOrderedFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

variable {T : RGTorusShape} {E : Finset CoefficientRgEdge}
variable (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
variable (V : JetKernel A.shell.p)

private theorem moment_even (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (X : CoefficientRgFiniteSource E) (heven : GrassmannEven (Z X)) (k : ℕ) :
    GrassmannEven (moment G A V Z k X) := by
  induction k with
  | zero => exact heven
  | succ k ih =>
    rw [moment]
    apply shellMoment_even
    split
    · exact ih
    · exact map_even _ (ih.mul (quadraticExp_even _))

/-- The physical interaction in the incoming shell units, with the
reference kinetic subtraction before field conversion. -/
@[expose] noncomputable def preparedInteraction (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (k : ℕ) (X : CoefficientRgFiniteSource E) : Algebra G.modes :=
  let U := connected G (moment G A V Z k X)
  if k = 0 then U else
    fieldMap G A V k (U + bilinearForm G.modes (kineticSubtraction G A V k))

private theorem preparedInteraction_exp_of_evenMoment
    (Z : CoefficientRgFiniteSource E → Algebra G.modes) (k : ℕ)
    (X : CoefficientRgFiniteSource E) (hEven : GrassmannEven (moment G A V Z k X))
    (hVac : grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0) :
    let Y := moment G A V Z k X
    let W := preparedInteraction G A V Z k X
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let P := G.projection (physicalNativeShellChart A) (k+1)
    IsNilpotent W ∧ finiteVolumeShellMoment C LinearMap.id P (IsNilpotent.exp W) =
      (grassmannScalarPart G.modes Y)⁻¹ • moment G A V Z (k+1) X := by
  intro Y W C P
  let aug := grassmannScalarPart G.modes
  have hY : aug ((aug Y)⁻¹ • Y) = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hVac]
  obtain ⟨hNil,hExp⟩ := finiteVolume_exp_connectedInteraction _ (hEven.smul _) hY
  by_cases hk : k = 0
  · have hW : W = connected G Y := ite_eq_left hk
    refine ⟨hW.symm ▸ hNil, ?_⟩
    rw [hW, show IsNilpotent.exp (connected G Y) = (aug Y)⁻¹ • Y from hExp, moment]
    simp only [ite_eq_left hk, Y, finiteVolumeShellMoment, map_smul, C, P, aug]
  · let J := bilinearForm G.modes (kineticSubtraction G A V k)
    let S := fieldMap G A V k
    have hW : W = S (connected G Y + J) := ite_eq_right hk
    have hJ : IsNilpotent J := ⟨_,bilinearForm_pow_eq_zero _⟩
    have hComm : Commute (connected G Y) J := ((bilinearForm_even _).commute _).symm
    have hSum := hComm.isNilpotent_add hNil hJ
    refine ⟨hW.symm ▸ hSum.map S, ?_⟩
    have he : IsNilpotent.exp W =
        (aug Y)⁻¹ • S (Y * bilinearExp G.modes (kineticSubtraction G A V k)) := by
      rw [hW, ← IsNilpotent.map_exp hSum, IsNilpotent.exp_add_of_commute hComm hNil hJ,
        show IsNilpotent.exp (connected G Y) = (aug Y)⁻¹ • Y from hExp,
        ← bipartiteBilinearExp_eq_nilpotent_exp, smul_mul_assoc, map_smul]
    rw [he, moment]
    simp only [ite_eq_right hk, S, Y, finiteVolumeShellMoment, map_smul, C, P, aug]

/-- Exponentiating the prepared physical interaction recovers the
old vacuum-normalized input to the actual finite shell contraction. -/
theorem preparedInteraction_exp
    (Z : CoefficientRgFiniteSource E → Algebra G.modes) (k : ℕ)
    (X : CoefficientRgFiniteSource E) (hEven : GrassmannEven (Z X))
    (hVac : grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0) :
    let Y := moment G A V Z k X
    let W := preparedInteraction G A V Z k X
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let P := G.projection (physicalNativeShellChart A) (k+1)
    IsNilpotent W ∧ finiteVolumeShellMoment C LinearMap.id P (IsNilpotent.exp W) =
      (grassmannScalarPart G.modes Y)⁻¹ • moment G A V Z (k+1) X :=
  preparedInteraction_exp_of_evenMoment G A V Z k X (moment_even G A V Z X hEven k) hVac

private theorem shellOutput_of_reconstruction
    (K : PosWord → Raw) (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (m k : ℕ) (X : CoefficientRgFiniteSource E) (δ : Algebra G.modes)
    (hEven : GrassmannEven (moment G A V Z k X))
    (hVac : grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0)
    (hδ : bulk G A V K m k X + δ = connected G (moment G A V Z k X)) :
    let W := preparedBulk G A V K m k X + preparedDefect G A V k δ
    (shellOutput G A V k W).1 = connected G (moment G A V Z (k+1) X) ∧
      (shellOutput G A V k W).2 = augmentationRatio G A V Z k X := by
  intro W
  let Y := moment G A V Z k X
  let aug := grassmannScalarPart G.modes
  let N := finiteVolumeShellMoment
    (physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1)
    LinearMap.id (G.projection (physicalNativeShellChart A) (k+1)) (IsNilpotent.exp W)
  let M := moment G A V Z (k+1) X
  have hW : W = preparedInteraction G A V Z k X := by
    by_cases hk : k = 0
    · simpa only [W, preparedBulk, preparedDefect, preparedInteraction, ite_eq_left hk] using hδ
    · simp only [W, preparedBulk, preparedDefect, preparedInteraction, ite_eq_right hk, ← map_add, ← hδ]
      congr 1
      abel
  have hN : N = (aug Y)⁻¹ • M := by
    dsimp only [N]
    rw [hW]
    exact (preparedInteraction_exp_of_evenMoment G A V Z k X hEven hVac).2
  have hRatio : aug N = aug M / aug Y := by
    rw [hN, map_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]
  refine ⟨?_, hRatio⟩
  change finiteVolumeConnectedInteraction ((aug N)⁻¹ • N) =
    finiteVolumeConnectedInteraction ((aug M)⁻¹ • M)
  rw [hRatio, hN, div_eq_mul_inv, mul_inv_rev, smul_smul, inv_inv]
  rw [mul_comm (aug Y) _, mul_assoc, mul_inv_cancel₀ hVac, mul_one]

private theorem add_defect_succ (K : PosWord → Raw)
    (Z : CoefficientRgFiniteSource E → Algebra G.modes) (m k : ℕ) (X : CoefficientRgFiniteSource E) :
    bulk G A V K m (k+1) X + defect G A V K Z m (k+1) X =
      (shellOutput G A V k (preparedBulk G A V K m k X +
        preparedDefect G A V k (defect G A V K Z m k X))).1 := by
  let B := preparedBulk G A V K m k X
  let L := bulk G A V K m (k+1) X
  let Q := (shellOutput G A V k B).1
  let M := (shellOutput G A V k (B + preparedDefect G A V k (defect G A V K Z m k X))).1
  change L + ((M-Q)+(Q-L)) = M
  rw [← add_sub_assoc, sub_add_cancel, add_comm L, sub_add_cancel]

/-- The finite chart reconstruction agrees with the independently
contracted polynomial and yields the interacting augmentation ratio.
Only earlier augmentations enter the normalization of the input. -/
theorem reconstruct_of_incoming_vacua
    (K : PosWord → Raw) (Z : CoefficientRgFiniteSource E → Algebra G.modes) (m j : ℕ)
    (X : CoefficientRgFiniteSource E) (heven : GrassmannEven (Z X))
    (hVac : ∀ k ≤ j, grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0) :
    bulk G A V K m (j+1) X + defect G A V K Z m (j+1) X =
        connected G (moment G A V Z (j+1) X) ∧
      (shellOutput G A V j (preparedBulk G A V K m j X +
        preparedDefect G A V j (defect G A V K Z m j X))).2 = augmentationRatio G A V Z j X := by
  induction j with
  | zero =>
    have h : bulk G A V K m 0 X + defect G A V K Z m 0 X = connected G (moment G A V Z 0 X) := by
      change bulk G A V K m 0 X + (connected G (Z X) - bulk G A V K m 0 X) = _
      rw [add_comm, sub_add_cancel]
      rfl
    obtain ⟨hField,hRatio⟩ := shellOutput_of_reconstruction G A V K Z m 0 X _
      heven (hVac 0 le_rfl) h
    exact ⟨(add_defect_succ G A V K Z m _ X).trans hField,hRatio⟩
  | succ j ih =>
    have hOld := (ih (fun k hk => hVac k (hk.trans (Nat.le_succ j)))).1
    obtain ⟨hField,hRatio⟩ := shellOutput_of_reconstruction G A V K Z m (j+1) X _
      (moment_even G A V Z X heven (j+1)) (hVac (j+1) le_rfl) hOld
    exact ⟨(add_defect_succ G A V K Z m _ X).trans hField,hRatio⟩

/-- The joint rooted envelope gives the leg-character periodization.
On the exact projection the finite reconstruction then gives every
ordered Taylor coefficient of the independently contracted model. -/
theorem orderedAt_of_rootMass_and_vacua
    (K : PosWord → Raw) (Z : CoefficientRgFiniteSource E → Algebra G.modes) (j : ℕ)
    (hRows : SourceRows (E := E) G A V K j)
    (hVac : ∀ᶠ X in 𝓝 0, GrassmannEven (Z X) ∧
      ∀ k ≤ j, grassmannScalarPart G.modes (moment G A V Z k X) ≠ 0) :
    OrderedAt G A V K Z j := by
  unfold OrderedAt
  intro C F u U W
  refine ⟨hRows, ?_, ?_, ?_⟩
  · intro m X
    exact F.orderedField_eq_periodizedSourceValue_of_rootMass m (j+1) E X (C.pair u.1) U
      (fun k _ e => hRows k e)
  · intro e
    exact physicalT2_sourceRemainder A j e (W [e])
  · intro m word I
    have h : (fun X => (monomialBasis G.modes).coord I
        (bulk G A V K m (j+1) X + defect G A V K Z m (j+1) X)) =ᶠ[𝓝 0]
        fun X => (monomialBasis G.modes).coord I
          (connected G (moment G A V Z (j+1) X)) := by
      filter_upwards [hVac] with X hx
      exact congrArg ((monomialBasis G.modes).coord I)
        (reconstruct_of_incoming_vacua G A V K Z m j X hx.1 hx.2).1
    unfold coefficientRgSourceTaylorReadout
    rw [(h.iteratedFDeriv ℂ m).eq_of_nhds]

/-- The incoming marked sectors give joint rooted absolute mass for
the emitted rows at this shell. -/
theorem sourceRows_of_inputSectorMass
    (K : PosWord → Raw) (j : ℕ) {κ ρ c₁ cΓ cP x : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hτ : Real.sqrt cΓ / ρ ≤ 1/8) (hSmall : 2*(c₁/cΓ)*x < 1) :
    let C := physicalKernelChart A false
    let g := C.pair (PhysicalT2BulkHistory.state A V j).1
    let s := infraredScale C.shell j
    let U := sourceInput A V K j
    SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s c₁ cΓ cP →
    PhysicalT2SourceCovariant C.p U →
    (∀ {m : ℕ} (typ : Fin m → Fin 3), Summable (correctionSectorRow U typ κ ρ s)) →
    (∑' z, correctionSectorRow U (fun i : Fin 0 => i.elim0) κ ρ s z) < x →
    SourceRows (E := E) G A V K j := by
  intro C g s U hPair hCov hSector hOrd
  intro l e Y d a
  have hMass := (physicalT2_emittedEnvelope_mass_of_sectors hPair hc₁ hcΓ hρ hτ hSmall
    U hCov.norm_translate (fun _ => hSector) hOrd (Prod.snd ∘ Subtype.val ∘ e)).1
  exact physicalT2_sourceImages_summable_of_envelope g U U
    (physicalT2_orderedRoot_norm_le_of_sectors hPair hρ U U hCov.norm_translate hSector
      (fun _ _ _ _ => le_rfl)) hCov.norm_translate hκ (by positivity) hPair.scale_pos
    (physicalKernelGrid G A).period (Subtype.val ∘ e) hMass d a

/-- The measured carry localizes the singleton at the source anchor.
On a longer word the same shell normalization carries every slot. -/
theorem sourceInput_succ_cons (K : PosWord → Raw) (j : ℕ) (e : CoefficientRgEdge) (es : SourceWord) :
    let C := physicalKernelChart A false
    let h := (PhysicalT2BulkHistory.state A V j).1
    let U := sourceInput A V K j
    let W := orderedField (C.pair h) U
    let ζ := PhysicalT2BulkHistory.divisor A V j
    sourceInput A V K (j+1) (e::es) =
      match es with
      | [] => sourceRGRawAdd (sourceRGRawNormalize ζ (C.sourceR (j+1) e (W [e])))
          (sourceLocal e (fun w w' => C.sourceRead h U e ![jetBlackLabel w, jetWhiteLabel w'] / ζ))
      | _::_ => sourceRGRawNormalize ζ (W (e::es))
    := by
  have hj : j+1 ≠ 0 := by omega
  cases es
  · simp only [sourceInput, KernelChart.measuredSource, KernelChart.sourceInput,
      KernelChart.sourceNext, and_true, PhysicalT2BulkHistory.divisor]
    rw [ite_eq_left hj]
  · funext n a x
    simp only [sourceInput, KernelChart.measuredSource, KernelChart.sourceInput, KernelChart.sourceNext,
      List.cons_ne_nil, and_false, ite_false, sourceRGRawAdd, add_zero, PhysicalT2BulkHistory.divisor]

/-- The subtraction and localized bilinear transform with the same
leg character. Higher source orders retain their ordered slots during
the field conversion. -/
theorem sourceInput_covariant_succ (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (K : PosWord → Raw) (j : ℕ)
    (h : PhysicalT2SourceCovariant A.shell.p (sourceInput A V K j)) :
    PhysicalT2SourceCovariant A.shell.p (sourceInput A V K (j+1)) := by
  intro t e
  let C := physicalKernelChart A false
  let u := PhysicalT2BulkHistory.state A V
  let U := sourceInput A V K
  let g := C.pair (u j).1
  let W := orderedField g (U j)
  let ζ := 1 + KernelChart.z (u (j+1)).1
  have hW := h.orderedField g t e
  cases e with
  | nil =>
    intro n a x
    exact (C.input (u (j+1)).1 (u (j+1)).2).translate n a x t
  | cons e es =>
    cases es with
    | nil =>
      let e' := physicalT2ShiftEdge t e
      change SourceRGRawTranslates C.p t (W [e']) (W [e]) at hW
      have hRem := physicalT2_rawNormalize_translate (physicalT2_sourceR_translate C (j+1) (e := e) hW) ζ
      have hLoc := physicalT2_sourceLocal_translate (e := e) hW ζ
      intro n a x
      change sourceRGRawAdd (sourceRGRawNormalize ζ (C.sourceR (j+1) e' (W [e'])))
        (sourceLocal e' (fun w w' => C.sourceRead (u j).1 (U j) e' ![jetBlackLabel w,jetWhiteLabel w'] / ζ))
        n a (fun i => x i+t) = _
      change _ = sourceRGRawAdd (sourceRGRawNormalize ζ (C.sourceR (j+1) e (W [e])))
        (sourceLocal e (fun w w' => C.sourceRead (u j).1 (U j) e ![jetBlackLabel w,jetWhiteLabel w'] / ζ))
        n a x * _
      unfold sourceRGRawAdd
      have hLoc' := hLoc n a x
      change sourceLocal e' (fun w w' => C.sourceRead (u j).1 (U j) e'
        ![jetBlackLabel w,jetWhiteLabel w'] / ζ) n a (fun i => x i+t) =
        sourceLocal e (fun w w' => C.sourceRead (u j).1 (U j) e
          ![jetBlackLabel w,jetWhiteLabel w'] / ζ) n a x * _ at hLoc'
      rw [hRem n a x,hLoc',add_mul]
    | cons b bs =>
      intro n a x
      simpa only [U, sourceInput, C, u, KernelChart.measuredSource, List.map_cons, KernelChart.sourceNext,
        KernelChart.sourceInput, List.cons_ne_nil, and_false, ite_false, sourceRGRawAdd, add_zero]
        using physicalT2_rawNormalize_translate hW ζ n a x

/-- Start the all-depth source covariance at the actual compensated
packet endpoint on the native chart. -/
theorem sourceInput_covariant_on_member
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (a c : {x : ℝ // 0 < x}) (σ : ℝ≥0) (hσ : 0 < σ) :
    let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
    firstBulkSourceMarkedNorm w a c σ < ⊤ →
    ∀ hw : firstBulkSourceMarkedNorm w a c 0 < ⊤,
      let O := P.O i y
      let A := movingNativeChart O
      let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
      let K : PosWord → Raw := fun e => physicalT2CorrectedSource Q P i y sites a c hw (e.1::e.2)
      ∀ j, PhysicalT2SourceCovariant A.shell.p (sourceInput A V K j) := by
  intro w hMarked hw O A V K j
  induction j with
  | zero =>
    have hInitial : sourceInput A V K 0 = physicalT2CorrectedSource Q P i y sites a c hw :=
      physicalT2_firstInput_eq_correctedSource Q P i y sites a c hw
    rw [hInitial]
    intro t e
    exact physicalNativeUVBulkSource_translate_of_markedNorm Q (P.K i) P.packingSize
      (P.packing i) sites y O (physicalT2OuterInput Q P i y sites a c hw) a c σ hσ hMarked e t
  | succ j ih => exact sourceInput_covariant_succ A V K j ih

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
