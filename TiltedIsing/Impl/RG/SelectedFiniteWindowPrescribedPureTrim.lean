-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedPureReadout
public import TiltedIsing.Impl.Reference.PlaneShellSymbol
import all TiltedIsing.Impl.Reference.PlaneShellSymbol

/-! # Trimmed canonical ordinary rows at the prescribed geometry -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

variable {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)

private noncomputable def prescribedSectorWickTrimTerm
    (D : AdaptedInfraredCutoffData) (geom : NativePositionShellGeometry) (U : NativePositionWords labels) (ζ : ℂ)
    {r : ℕ} (sector : Fin (r+1) → Fin 2) (keep : Fin 0 → Σ v, Fin (sector v).val)
    (N : ℕ) (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (x : SectorWickLabel labels sector) : ℂ :=
  planeLabelTerm D (fun x : SectorWickLabel labels sector => x.2.1.val.degree)
    (fun x => x.2.1.val.colors)
    (fun x => (x.2.1.val.trim (m := 0) (fun v => labels.directions _ (x.1 v))
      (by decide)).directions x.2.2)
    (fun x => x.2.1.val.trimmedCoefficient geom
      nativePositionTrimGeometryP 0 (fun v => labels.directions _ (x.1 v)) keep
      (by decide) (fun v => U _ (x.1 v)) (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ ζ x.2.2)
    N x α p

private theorem prescribedSectorWickTrimTerm_reindex
    (D : AdaptedInfraredCutoffData) (geom : NativePositionShellGeometry) (U : NativePositionWords labels) (ζ : ℂ)
    {r : ℕ} (sector : Fin (r+1) → Fin 2) (h : sector = fun _ => 0)
    (keep : Fin 0 → Σ v, Fin (sector v).val)
    (N : ℕ) (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (x : SectorWickLabel labels sector) :
    prescribedSectorWickTrimTerm labels D geom U ζ sector keep N α p x =
      prescribedSectorWickTrimTerm labels D geom U ζ (fun _ => 0) (noSource r) N α p
        (sectorWickEquiv labels sector h x) := by
  subst sector
  have hk : keep = noSource r := Subsingleton.elim _ _
  subst keep
  rfl

private theorem trimOrdinaryShellEquiv_read_atGeometry
    (D : AdaptedInfraredCutoffData) (geom : NativePositionShellGeometry) (d ζ : ℂ)
    (contacts : ∀ m, NativePositionLocalLabel m → ℂ)
    (U : NativePositionWords labels)
    (N : ℕ) (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) :
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRowsAtGeometry labels geom U
    let trim := nativePositionOrdinaryUntrimmedTrim labels
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellCoefficients labels nativePositionLocalWordLabels geom nativePositionTrimGeometryP
      d ζ U (nativePositionContactAtoms nativePositionLocalWordLabels contacts)
    ∀ x : TrimLabel deg dirs trim ⊕ NativePositionLocalLabel 0,
      (Sum.elim (fun l : TrimLabel deg dirs trim =>
          planeLabelTerm D (fun x : TrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
            (trimDirs deg dirs trim) (trimRows deg dirs F trim ζ) N l α p)
        (fun l => planeLabelTerm D (nativePositionLocalWordLabels.degree 0)
          (nativePositionLocalWordLabels.colors 0) (nativePositionLocalWordLabels.directions 0)
          (nativePositionContactAtoms nativePositionLocalWordLabels
            contacts 0) N l α p)) x =
      planeLabelTerm D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) N
        (trimOrdinaryShellEquiv labels x) α p := by
  intro deg col dirs F trim new rows x
  rcases x with ⟨l,b⟩ | l
  · rcases l with l | ⟨⟨r,t⟩,k⟩
    · have hCoeff :
          rows 0 (.carry l b) =
            ζ⁻¹ ^ (labels.degree 0 l / 2) •
              (nativePositionCarryTrim labels l).measure nativePositionTrimGeometryP (U 0 l) b := by
        dsimp [rows, nativePositionShellCoefficients]
        rw [one_pow, one_smul]
      have hx : trimOrdinaryShellEquiv labels (.inl ⟨.inl l, b⟩) = .carry l b := rfl
      rw [hx]
      simp only [Sum.elim_inl, planeLabelTerm, hCoeff]
      rfl
    · let sector := nativePositionTupleSector 0 (r := r)
      let hsector : sector = fun _ => 0 := funext nativePositionTupleSector_zero
      let y : SectorWickLabel labels sector :=
        (sectorWickEquiv labels sector hsector).symm ⟨t, k, b⟩
      have he := prescribedSectorWickTrimTerm_reindex labels D geom U ζ sector hsector
        (nativePositionTupleSource (m := 0)) N α p y
      rw [(sectorWickEquiv labels sector hsector).apply_symm_apply] at he
      change prescribedSectorWickTrimTerm labels D geom U ζ (fun _ => 0) (noSource r)
        N α p ⟨t, k, b⟩ = _
      rw [← he]
      have hScale : (fun i : Fin (r+1) => if sector i = 0 then (1 : ℂ)
          else d⁻¹) = fun _ => 1 := by simp [hsector]
      have hx : trimOrdinaryShellEquiv labels (.inl ⟨.inr ⟨⟨r,t⟩,k⟩, b⟩) =
          .wick r y.1 y.2.1.val y.2.1.property y.2.2 := rfl
      rw [hx]
      simp only [planeLabelTerm, rows, new, prescribedSectorWickTrimTerm,
        nativePositionShellCoefficients, nativePositionShellWordLabels,
        ite_true]
      rw [show (fun i : Fin (r+1) => if nativePositionTupleSector 0 i = 0 then (1 : ℂ)
          else d⁻¹) = fun _ => 1 from hScale]
  · rfl

/-- The shell's carry and Wick branches reindex the normalized trim,
and the added contact rows contribute their supplied local kernel. -/
theorem planeLeafSymbolInv_shellRows_of_trim_atGeometry
    (D : AdaptedInfraredCutoffData) (j : ℕ) (geom : NativePositionShellGeometry) (d ζ : ℂ)
    (U : NativePositionWords labels) (contacts : ∀ m, NativePositionLocalLabel m → ℂ)
    (K L : JetKernel D.shell.p)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s) :
    let deg := nativePositionOrdinaryUntrimmedDegree (labels.degree 0) (labels.colors 0)
    let col := nativePositionOrdinaryUntrimmedColors (labels.degree 0) (labels.colors 0)
    let dirs := nativePositionOrdinaryUntrimmedDirections (labels.degree 0) (labels.colors 0)
      (labels.directions 0)
    let F := nativePositionOrdinaryUntrimmedRowsAtGeometry labels geom U
    let trim := nativePositionOrdinaryUntrimmedTrim labels
    let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
    let A := nativePositionContactAtoms nativePositionLocalWordLabels contacts
    let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
    let rows := nativePositionShellCoefficients labels nativePositionLocalWordLabels geom
      nativePositionTrimGeometryP d ζ U A
    PlaneLeafSymbolInv D (fun x : TrimLabel deg dirs trim => deg x.1)
      (fun x => col x.1) (trimDirs deg dirs trim) (trimRows deg dirs F trim ζ) (j+1) c K →
    PlaneLeafSymbolInv D (nativePositionLocalWordLabels.degree 0) (nativePositionLocalWordLabels.colors 0)
      (nativePositionLocalWordLabels.directions 0) (A 0) (j+1) c L →
    PlaneLeafSymbolInv D (new.degree 0) (new.colors 0) (new.directions 0) (rows 0) (j+1) c
      (L.add K) := by
  classical
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro deg col dirs F trim c A new rows hTrim hContact n α p hp hcons
  rw [hL.symbol_add hK hκ hρ hs, add_comm (L.symbol (n+1) α p) (K.symbol (n+1) α p)]
  exact hasSum_scaled_sum_reindex (trimOrdinaryShellEquiv labels) _ _ _ (c (n+2))
    (K.symbol (n+1) α p) (L.symbol (n+1) α p) (hTrim n α p hp hcons) (hContact n α p hp hcons)
    (trimOrdinaryShellEquiv_read_atGeometry labels D geom d ζ contacts U (n+2) α p)

end TiltedIsing.Impl.Reference.Packet7R1
