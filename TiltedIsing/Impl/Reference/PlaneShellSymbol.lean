-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneUntrimmedContactSum
public import TiltedIsing.Impl.Reference.PlaneTrimLabel
public import TiltedIsing.Impl.Reference.PlanePureQuarticSymbol
import all TiltedIsing.Impl.Reference.PositionShellFinite
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # Regrouping plane trim branches into the ordinary receiving shell -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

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

/-- After the carry and Wick branches have been trimmed, the receiving
symbol adds the prescribed quartic atom on the same label family. -/
theorem planeLeafSymbolInv_shellRowsP_of_trim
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
    PlaneLeafSymbolInv D (fun x : TrimLabel deg dirs trim => deg x.1)
      (fun x => col x.1) (trimDirs deg dirs trim) (trimRows deg dirs F trim ζ) (j+1) c K →
    PlaneLeafSymbolInv D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) (j+1) c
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
  have hContact := nativePositionPrescribedContacts_zero_symbolInv D g w (j+1) n α p hp hcons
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

end TiltedIsing.Impl.Reference.Packet7R1
