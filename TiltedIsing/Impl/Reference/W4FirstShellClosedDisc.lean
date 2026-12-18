-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneCanonicalPrefixRows
public import TiltedIsing.Impl.Reference.W4FirstShellConservedHalf
public import TiltedIsing.Impl.Reference.W4FirstShellTrimDefect
import all TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.Reference.PlanePretrimMassScale
import TiltedIsing.Impl.Reference.PlanePureQuarticSymbol
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import Mathlib.Tactic

/-! # The first plane successor on the closed adapted disc (B3)

`PlaneShellSymbol`, `PlaneNormalizedTrimSymbol` and
`PlaneCanonicalPrefixRows` prove, on the strict adapted disc of radius
`2 * infraredScale D.shell (j+1)`, that the plane label sum of the trimmed rows of the untrimmed
integration (the carry, Wick and contact labels of `nativePositionShellRowsP`) represents the
symbol of `flowInput (j+1)`. The consumer `firstShellConservedSums_of_symbolInvClosed` needs the
closed disc. Every step of those proofs uses the momentum bound only through `≤ 2 * scale (j+1)`,
and the parent invariant lives on the strictly larger disc of radius `2 * scale j`, so the same
proofs give the closed version; this file restates them with `PlaneLeafSymbolInvClosed`. The
private reindexing of the shell labels is copied from `PlaneShellSymbol`, the
normalized trim is `planeLeafSymbolInv_normalized_trim` with `≤` for `<`, and the contact
invariant is `nativePositionPrescribedContacts_zero_symbolInv` with the same proof. -/

public section

open MeasureTheory Filter
open scoped BigOperators Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

/-- Closed-disc form of `nativePositionPrescribedContacts_zero_symbolInv`: the proof does
not use the momentum bound, so the invariant holds on the closed adapted disc. -/
theorem packet7W4_prescribedContacts_zero_symbolInvClosed
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) :
    let labels := nativePositionLocalWordLabels
    let U := nativePositionContactAtoms labels (nativePositionPrescribedContacts D g w j)
    PlaneLeafSymbolInvClosed D (labels.degree 0) (labels.colors 0) (labels.directions 0) (U 0) j
      (fun f => (packet7C3SeedPhysicalFactor D f : ℂ))
      (jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D j g)) := by
  classical
  intro labels U d β p _ _
  have hContact (l : NativePositionLocalLabel 0) :
      U 0 l = VectorMeasure.dirac 0 (nativePositionPrescribedOrdinaryContacts D g j l) := rfl
  let l₀ : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
  let q := packet7C3ComplexQuartic D j g
  let K := jetLocalQuartic D.shell.p q
  let F (l : NativePositionLocalLabel 0) := (packet7C3SeedPhysicalFactor D (d+2) : ℂ) *
    planeLabelTerm D (labels.degree 0) (labels.colors 0) (labels.directions 0) (U 0)
      (d+2) l β p
  change HasSum F (K.symbol (d+1) β p)
  have hAt : F l₀ = K.symbol (d+1) β p := by
    by_cases hd : d = 2
    · subst d
      have hU : U 0 l₀ = VectorMeasure.dirac 0 (q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2) := by
        let a := q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2
        rw [hContact l₀]
        change VectorMeasure.dirac 0
          (if nativePositionLocalQuarticColors = nativePositionLocalQuarticColors then a else 0) = _
        rw [ite_eq_left rfl]
      have hdeg : labels.degree 0 l₀ = 4 := rfl
      unfold F planeLabelTerm
      simp only [dite_eq_left hdeg, hU]
      exact planeLocalQuarticAtom_weighted_symbol D q β p
    · have hd' : labels.degree 0 l₀ ≠ d + 2 := by
        change 4 ≠ d + 2
        omega
      have hz : K.symbol (d + 1) β p = 0 := by
        apply JetKernel.onsite_symbol_of_degree_ne
        omega
      simp [F, planeLabelTerm, hd', hz]
  rw [← hAt]
  refine hasSum_single l₀ fun l hl => ?_
  have hU : U 0 l = 0 := by
    rcases l with l | l
    · rw [hContact (.inl l)]
      exact VectorMeasure.dirac_zero
    · have h : l ≠ nativePositionLocalQuarticColors := by
        intro heq
        exact hl (congrArg Sum.inr heq)
      rw [hContact (.inr l)]
      change VectorMeasure.dirac 0 (if l = nativePositionLocalQuarticColors then
        q / ((packet7C3Parameters D).sqrtDisc : ℂ)^2 else 0) = _
      rw [ite_eq_right h, VectorMeasure.dirac_zero]
  simp only [F, planeLabelTerm_of_zero D _ _ _ _ _ _ hU, mul_zero]

/-- Closed-disc form of `planeLeafSymbolInv_normalized_trim`: the concrete trim branches
represent the canonical normalized remainder at conserved momenta of the closed adapted disc of
radius `2 * infraredScale D.shell (j+1)`, from the invariant of the parent on the strict disc of
radius `2 * infraredScale D.shell j`. The lattice side is `packet7W4_latticeTrim_defect`. -/
theorem packet7W4_planeLeafSymbolInvClosed_normalized_trim (D : AdaptedInfraredCutoffData)
    {I : Type*} (deg : I → ℕ) (col : ∀ l, Fin (deg l) → Bool × Bool)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ) [Countable I]
    (trim : ∀ l, NativePositionTrim (deg l) 0 (dirs l)) (ζ : ℂ) (hζ : ζ ≠ 0)
    (K : JetKernel D.shell.p) (j : ℕ) (c : ℕ → ℂ) (hc : ∀ n, c (n+2) ≠ 0)
    (hInv : PlaneLeafSymbolInv D deg col dirs U j c K)
    (hNeutral : ∀ l, PlaneFlavourNeutral D (col l) ∨ U l = 0)
    (hNeutralK : K.ReferenceFlavorNeutral)
    {κ ρ r Cscale R κK ρK : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r)
    (hdeg : ∀ l, 0 < deg l) (hDirs : ∀ l i, (dirs l i).length ≤ 2)
    (hmass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ (r/2) r dirs U < ⊤)
    (hnormalizedMass : nativeJetPlaneFamilyMass (m := 0) deg κ ρ (r/2) r dirs
      (fun l => (ζ⁻¹ ^ (deg l / 2)) • U l) < ⊤)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale) (hRs : planeSlotConst D * R ≤ Cscale * (r/2))
    (hρCscale : Cscale ^ 2 ≤ ρ) (hregion : 2 * infraredScale D.shell (j+1) ≤ R)
    (hκK : 0 < κK) (hρK : 0 < ρK)
    (hK : K.FiniteAt κK ρK (infraredScale D.shell (j+1)))
    (hKN : (K.normalize ζ).FiniteAt κK ρK (infraredScale D.shell (j+1))) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK (infraredScale D.shell (j+1)) →
    PlaneLeafSymbolInvClosed D (fun x : TrimLabel deg dirs trim => deg x.1)
      (fun x => col x.1) (trimDirs deg dirs trim) (trimRows deg dirs U trim ζ) (j+1) c
      ((K.normalize ζ).trim D.shell (j+1)) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro htrim n α p hp hcons
  let s := infraredScale D.shell (j+1)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hpR i := (hp i).trans hregion
  have hpj (i) : momentumNorm (D.A (p i)) < 2 * infraredScale D.shell j := by
    have hs' : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
    refine lt_of_le_of_lt (hp i) ?_
    rw [infraredScale_succ]
    linarith
  have hsize := planeLabelSizeData_of_planeMass D deg dirs U hκ.le hρ (half_pos hr)
    hdeg hDirs hmass.ne (R := R) hR hCscale hRs hρCscale
  let P := K.symbol (n+1) α p
  let V := (JetKernel.localize D.shell.p s (K.localReadout s)).symbol (n+1) α p
  have hP := hInv n α p hpj hcons
  have hRaw : HasSum (fun l => planeLabelTerm D deg col dirs U (n+2) l α p)
      ((c (n+2))⁻¹ * P) := by
    apply (hP.mul_left (c (n+2))⁻¹).congr_fun
    intro l
    rw [← mul_assoc, inv_mul_cancel₀ (hc n), one_mul]
  have hRead := planeLabelLoc_hasSum_of_symbolInv D deg col dirs U K j c (hc 0)
    hInv hNeutral hNeutralK hκ.le hρ (half_pos hr) hr hR hmass hsize
    hκK hρK hs hK n α p hpR hcons
  have hLocal : HasSum (fun l => planeLabelLoc D deg col dirs U (n+2) l α p)
      ((c (n+2))⁻¹ * V) := by
    apply (hRead.mul_left (c (n+2))⁻¹).congr_fun
    intro l
    rw [← mul_assoc, inv_mul_cancel₀ (hc n), one_mul]
  have hPlane := (planeLabelTrim_hasSum_of_pretrimMasses D deg col dirs U trim ζ
    κ ρ r Cscale R hκ hρ hr hdeg hDirs hmass.ne hnormalizedMass (n+2) α p hcons hζ
    hNeutral hRaw hR hCscale hRs hρCscale hpR).2.mul_left (c (n+2))
  rw [packet7W4_latticeTrim_defect D (j+1) K ζ hκK hρK hs hKN htrim n α p hp hcons, ← mul_sub]
  rw [hLocal.tsum_eq] at hPlane
  convert hPlane using 1
  rw [← mul_sub, mul_left_comm (c (n+2)), ← mul_assoc (c (n+2)), mul_inv_cancel₀ (hc n), one_mul]

section ClosedMachinery

variable {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)

private abbrev SectorWickBranch {r : ℕ} (sector : Fin (r+1) → Fin 2)
    (p : ∀ v, I (sector v)) :=
  Σ K : {K : NativePositionRetainedSubset (fun v => labels.degree _ (p v))
    (fun v => labels.colors _ (p v)) // 0 < K.pairs},
    (K.val.trim (m := 0) (fun v => labels.directions _ (p v)) (by decide)).Branch

private abbrev SectorWickLabel {r : ℕ} (sector : Fin (r+1) → Fin 2) :=
  Σ p : (∀ v, I (sector v)), SectorWickBranch labels sector p

private def sectorWickEquiv {r : ℕ} (sector : Fin (r+1) → Fin 2)
    (h : sector = fun _ => 0) :
    SectorWickLabel labels sector ≃ SectorWickLabel labels (fun _ : Fin (r+1) => 0) := by
  subst sector
  exact Equiv.refl _

private noncomputable def sectorWickTrimTerm
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels) (ζ : ℂ)
    {r : ℕ} (sector : Fin (r+1) → Fin 2) (keep : Fin 0 → Σ v, Fin (sector v).val)
    (N : ℕ) (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (x : SectorWickLabel labels sector) : ℂ :=
  planeLabelTerm D (fun x : SectorWickLabel labels sector => x.2.1.val.degree)
    (fun x => x.2.1.val.colors)
    (fun x => (x.2.1.val.trim (m := 0) (fun v => labels.directions _ (x.1 v))
      (by decide)).directions x.2.2)
    (fun x => x.2.1.val.trimmedCoefficient (nativePositionShellGeometryP D g j)
      nativePositionTrimGeometryP 0 (fun v => labels.directions _ (x.1 v)) keep
      (by decide) (fun v => U _ (x.1 v)) (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ ζ x.2.2)
    N x α p

private theorem sectorWickTrimTerm_reindex
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels) (ζ : ℂ)
    {r : ℕ} (sector : Fin (r+1) → Fin 2) (h : sector = fun _ => 0)
    (keep : Fin 0 → Σ v, Fin (sector v).val)
    (N : ℕ) (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (x : SectorWickLabel labels sector) :
    sectorWickTrimTerm labels D g j U ζ sector keep N α p x =
      sectorWickTrimTerm labels D g j U ζ (fun _ => 0) (noSource r) N α p
        (sectorWickEquiv labels sector h x) := by
  subst sector
  have hk : keep = noSource r := Subsingleton.elim _ _
  subst keep
  rfl

local notation "Parent" => Sum (I 0)
  (NativePositionOrdinaryWickIndex (labels.degree 0) (labels.colors 0))

private noncomputable def trimOrdinaryShellEquiv :
    (TrimLabel (nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0))
      (nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
        (labels.directions 0)) (nativePositionOrdinaryUntrimmedTrim labels) ⊕
      NativePositionLocalLabel 0) ≃
    NativePositionShellLabel labels (C := NativePositionLocalLabel) 0 :=
  let trim := nativePositionOrdinaryUntrimmedTrim labels
  let first := Equiv.sumSigmaDistrib (fun x : Parent => (trim x).Branch)
  let wick := (Equiv.sigmaAssoc (fun x : (Σ r : ℕ, Fin (r+1) → I 0) =>
    fun K : {K : NativePositionRetainedSubset (fun v => labels.degree 0 (x.2 v))
      (fun v => labels.colors 0 (x.2 v)) // 0 < K.pairs} =>
      (K.val.trim (m := 0) (fun v => labels.directions 0 (x.2 v)) (by decide)).Branch))
  let wick' := (Equiv.sigmaAssoc (fun r (p : Fin (r+1) → I 0) =>
    SectorWickBranch labels (fun _ => 0) p))
  let transport : (Σ r : ℕ, SectorWickLabel labels (fun _ : Fin (r+1) => 0)) ≃
      (Σ r : ℕ, SectorWickLabel labels (nativePositionTupleSector 0 (r := r))) :=
    Equiv.sigmaCongrRight fun r =>
      (sectorWickEquiv labels _ (funext nativePositionTupleSector_zero)).symm
  ((first.trans (Equiv.sumCongr (Equiv.refl _) (wick.trans (wick'.trans transport)))).sumCongr
    (Equiv.refl _)).trans ((Equiv.sumAssoc _ _ _).trans
      (positionShellLabelEquiv labels (C := NativePositionLocalLabel) 0))

private theorem trimOrdinaryShellEquiv_read
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : NativePositionWords labels)
    (N : ℕ) (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) :
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRows (labels.degree 0) (labels.colors 0) D g j
      (labels.directions 0) (U 0)
    let ζ := nativeDivisor D g (j+1)
    let trim := nativePositionOrdinaryUntrimmedTrim labels
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U
      (nativePositionPrescribedContacts D g w (j+1))
    ∀ x : TrimLabel deg dirs trim ⊕ NativePositionLocalLabel 0,
      (Sum.elim (fun l : TrimLabel deg dirs trim =>
          planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
            (trimDirs deg dirs trim) (trimRows deg dirs F trim ζ) N l α p)
        (fun l => planeLabelTerm D (nativePositionLocalWordLabels.degree 0)
          (nativePositionLocalWordLabels.colors 0) (nativePositionLocalWordLabels.directions 0)
          (nativePositionContactAtoms nativePositionLocalWordLabels
            (nativePositionPrescribedContacts D g w (j+1)) 0) N l α p)) x =
      planeLabelTerm D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) N
        (trimOrdinaryShellEquiv labels x) α p := by
  intro deg col dirs F ζ trim new rows x
  rcases x with ⟨l,b⟩ | l
  · rcases l with l | ⟨⟨r,t⟩,k⟩
    · have hCoeff :
          rows 0 (.carry l b) =
            ζ⁻¹ ^ (labels.degree 0 l / 2) •
              (nativePositionCarryTrim labels l).measure nativePositionTrimGeometryP (U 0 l) b := by
        dsimp [rows, nativePositionShellRowsP, nativePositionShellCoefficients]
        rw [one_pow, one_smul, nativePositionPlaneOutputDivisor_eq]
      have hx : trimOrdinaryShellEquiv labels (.inl ⟨.inl l, b⟩) = .carry l b := rfl
      rw [hx]
      simp only [Sum.elim_inl, planeLabelTerm, hCoeff]
      rfl
    · let sector := nativePositionTupleSector 0 (r := r)
      let hsector : sector = fun _ => 0 := funext nativePositionTupleSector_zero
      let y : SectorWickLabel labels sector :=
        (sectorWickEquiv labels sector hsector).symm ⟨t, k, b⟩
      have he := sectorWickTrimTerm_reindex labels D g j U ζ sector hsector
        (nativePositionTupleSource (m := 0)) N α p y
      rw [(sectorWickEquiv labels sector hsector).apply_symm_apply] at he
      change sectorWickTrimTerm labels D g j U ζ (fun _ => 0) (noSource r)
        N α p ⟨t, k, b⟩ = _
      rw [← he]
      have hScale : (fun i : Fin (r+1) => if sector i = 0 then (1 : ℂ)
          else (nativeDivisor D g j)⁻¹) = fun _ => 1 := by simp [hsector]
      have hx : trimOrdinaryShellEquiv labels (.inl ⟨.inr ⟨⟨r,t⟩,k⟩, b⟩) =
          .wick r y.1 y.2.1.val y.2.1.property y.2.2 := rfl
      rw [hx]
      simp only [planeLabelTerm, rows, new, sectorWickTrimTerm, nativePositionShellRowsP,
        nativePositionShellCoefficients, nativePositionShellWordLabels,
        nativePositionPlaneOutputDivisor_eq, ζ, ite_true]
      rw [show (fun i : Fin (r+1) => if nativePositionTupleSector 0 i = 0 then (1 : ℂ)
          else (nativeDivisor D g j)⁻¹) = fun _ => 1 from hScale]
  · rfl

private theorem hasSum_scaled_sum_reindex {A B C : Type*} (e : A ⊕ B ≃ C)
    (f : A → ℂ) (g : B → ℂ) (F : C → ℂ) (c a b : ℂ)
    (hf : HasSum (fun x => c * f x) a) (hg : HasSum (fun x => c * g x) b)
    (he : ∀ x, Sum.elim f g x = F (e x)) :
    HasSum (fun x => c * F x) (a+b) := by
  apply e.hasSum_iff.mp
  have h := HasSum.sum (f := Sum.elim (fun x => c * f x) (fun x => c * g x)) hf hg
  apply h.congr_fun
  intro x
  cases x with
  | inl x => exact congrArg (c * ·) (he (.inl x)).symm
  | inr x => exact congrArg (c * ·) (he (.inr x)).symm

/-- Closed-disc form of `planeLeafSymbolInv_shellRowsP_of_trim`: after the carry and Wick
branches have been trimmed, the receiving symbol adds the prescribed quartic atom on the same
label family. -/
theorem packet7W4_planeLeafSymbolInvClosed_shellRowsP_of_trim
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (U : NativePositionWords labels) (K : JetKernel D.shell.p)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : K.FiniteAt κ ρ s) :
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRows (labels.degree 0) (labels.colors 0) D g j
      (labels.directions 0) (U 0)
    let ζ := nativeDivisor D g (j+1)
    let trim := nativePositionOrdinaryUntrimmedTrim labels
    let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U
      (nativePositionPrescribedContacts D g w (j+1))
    PlaneLeafSymbolInvClosed D (fun x : TrimLabel deg dirs trim => deg x.1)
      (fun x => col x.1) (trimDirs deg dirs trim) (trimRows deg dirs F trim ζ) (j+1) c K →
    PlaneLeafSymbolInvClosed D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) (j+1) c
      ((jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D (j+1) g)).add K) := by
  classical
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro deg col dirs F ζ trim c new rows hTrim n α p hp hcons
  let L := jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D (j+1) g)
  have hL : L.FiniteAt κ ρ s :=
    (jetLocalQuartic_isOnsite _ _).finiteAt_of_degree_bound 4
      (fun n hn a x => by
        simp [jetLocalQuartic, JetKernel.onsite, show n ≠ 4 by omega]) κ ρ s
  rw [hL.symbol_add hK hκ hρ hs]
  have hContact := packet7W4_prescribedContacts_zero_symbolInvClosed D g w (j+1) n α p hp hcons
  have hT := hTrim n α p hp hcons
  rw [add_comm (L.symbol (n+1) α p) (K.symbol (n+1) α p)]
  let f (l : TrimLabel deg dirs trim) :=
    planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
      (trimDirs deg dirs trim) (trimRows deg dirs F trim ζ) (n+2) l α p
  let b (l : NativePositionLocalLabel 0) :=
    planeLabelTerm D (nativePositionLocalWordLabels.degree 0)
      (nativePositionLocalWordLabels.colors 0) (nativePositionLocalWordLabels.directions 0)
      (nativePositionContactAtoms nativePositionLocalWordLabels
        (nativePositionPrescribedContacts D g w (j+1)) 0) (n+2) l α p
  let read (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 0) :=
    planeLabelTerm D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) (n+2) l α p
  exact hasSum_scaled_sum_reindex (trimOrdinaryShellEquiv labels) f b read (c (n+2))
    (K.symbol (n+1) α p) (L.symbol (n+1) α p) hT hContact
    (trimOrdinaryShellEquiv_read labels D g w j U (n+2) α p)

/-- **B2 and B3 together, closed disc.** The concrete plane shell reinstates the quartic of the
native history after trimming the signed unrescaled integration symbol: from the strict-disc
invariant of the untrimmed rows and the canonical integration output at depth `j` (a plane label
sum) to the closed-disc invariant of `nativePositionShellRowsP` and `flowInput` at depth `j+1`.
Closed-disc form of `planeLeafSymbolInv_nativeOrdinaryHistory_succ_of_untrimmed`, with the
initial irrelevant kernel `V₀` arbitrary ( takes `V₀ = 0`) and the flavour neutrality of the
canonical integration output `K` a hypothesis instead of a consequence of the pure flow. -/
theorem packet7W4_planeLeafSymbolInvClosed_flowInput_succ_of_untrimmed
    {I : Fin 2 → Type*} [Countable (I 0)] (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ) (V₀ : JetKernel D.shell.p)
    (U : NativePositionWords labels) {κ ρ r Cscale R κK ρK : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hr : 0 < r)
    (hR : 0 ≤ R) (hCscale : 1 ≤ Cscale) (hRs : planeSlotConst D * R ≤ Cscale * (r/2))
    (hρCscale : Cscale ^ 2 ≤ ρ/2) (hregion : 2 * infraredScale D.shell (j+1) ≤ R)
    (hκK : 0 < κK) (hρK : 0 < ρK) :
    let z := nativeStepRatio D g
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let H := packet7C3NativeOrdinaryHistory D g
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let K := G.integration j (G.flowInput D.shell H V₀ j)
    let ζ := nativeDivisor D g (j+1)
    let s := infraredScale D.shell (j+1)
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRows (labels.degree 0) (labels.colors 0) D g j
      (labels.directions 0) (U 0)
    let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U
      (nativePositionPrescribedContacts D g w (j+1))
    ζ ≠ 0 → ‖ζ⁻¹‖ ≤ 2 → K.ReferenceFlavorNeutral →
    K.FiniteAt κK ρK s → (K.normalize ζ).FiniteAt κK ρK s →
    ((K.normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK s →
    (∀ l i, (dirs l i).length ≤ 2) →
    (∀ l, PlaneFlavourNeutral D (col l) ∨ F l = 0) →
    nativeJetPlaneFamilyMass (m := 0) deg κ ρ r r dirs F < ⊤ →
    PlaneLeafSymbolInv D deg col dirs F j c K →
    PlaneLeafSymbolInvClosed D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) (j+1) c
      (G.flowInput D.shell H V₀ (j+1)) := by
  intro z G H sampling K ζ s deg col dirs F c new rows hζ hζsmall hKNeutral hK hKN htrim hdirs
    hNeutral hmass hInv
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hc (n : ℕ) : c (n+2) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    have hbase := packet7C3PositionScale_pos D
    have hscale : 0 < infraredScale D.shell 0 := div_pos D.shell.dStar.property (by positivity)
    unfold packet7C3SeedPhysicalFactor
    exact (mul_pos (pow_pos hbase _) (pow_pos (div_pos (Real.sqrt_pos.mpr hscale) hbase) _)).ne'
  have hDeg (l) : 0 < deg l := by
    cases l with
    | inl l => exact labels.positive 0 l
    | inr x => exact x.2.val.degree_pos
  have hNormMass := (nativeJetPlaneFamilyMass_half_normalize_le deg κ ρ r hρ.le hr dirs F
    ζ hζsmall).trans_lt (ENNReal.mul_lt_top (by norm_num) hmass)
  have hUnnormMass := (nativeJetPlaneFamilyMass_half_normalize_le deg κ ρ r hρ.le hr dirs F
    1 (by norm_num)).trans_lt (ENNReal.mul_lt_top (by norm_num) hmass)
  simp only [inv_one, one_pow, one_smul] at hUnnormMass
  have hTrimSymbol := packet7W4_planeLeafSymbolInvClosed_normalized_trim D deg col dirs F
    (nativePositionOrdinaryUntrimmedTrim labels) ζ hζ K j c hc hInv hNeutral hKNeutral
    hκ (half_pos hρ) hr hDeg hdirs hUnnormMass hNormMass hR hCscale hRs hρCscale hregion
    hκK hρK hK hKN htrim
  have hShell := packet7W4_planeLeafSymbolInvClosed_shellRowsP_of_trim labels D g w j U _
    hκK.le hρK hs htrim hTrimSymbol
  have hFlow : G.flowInput D.shell H V₀ (j+1) =
      (jetLocalQuartic D.shell.p (packet7C3ComplexQuartic D (j+1) g)).add
        ((K.normalize ζ).trim D.shell (j+1)) := by
    rw [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow_succ]
    congr 1
    apply JetKernel.ext_value
    funext n a x
    simp [H, packet7C3NativeOrdinaryHistory, JetKernel.localize, JetKernel.add,
      JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  exact hFlow.symm ▸ hShell

end ClosedMachinery

end TiltedIsing.Impl.Reference.Packet7R1
