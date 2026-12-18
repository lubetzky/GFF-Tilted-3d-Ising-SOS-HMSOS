-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryGroupedKineticLimit
public import TiltedIsing.Impl.Reference.PositionQuarticNativeError
import TiltedIsing.Impl.Reference.PositionQuarticWickContact
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import TiltedIsing.Impl.Reference.PositionQuarticTaylorLimit

/-! # Native quartic mesh in the grouped retained-cut convention -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

private theorem ordinaryCut_unit_eq_sectorZero
    {r : ℕ} {f : Fin (r+1) → ℕ} {β : ∀ k, Fin (f k) → Bool × Bool}
    (K : NativePositionRetainedSubset f β) (G : NativePositionShellGeometry)
    (dirs : ∀ k, Fin (f k) → List (Fin 2)) (U : ∀ k, ∀ m : Fin 2, VM (f k) m.val) :
    K.coefficient G 0 dirs (Fin.elim0 : Fin 0 → Σ k, Fin 0)
        (fun k => U k 0) (fun _ => 1) 1 =
      K.coefficient G 0 dirs
        (Fin.elim0 : Fin 0 → Σ k, Fin (nativePositionTupleSector 0 k).val)
        (fun k => U k (nativePositionTupleSector 0 k)) (fun _ => 1) 1 := by
  let input (src : Fin (r+1) → Fin 2) :=
    K.coefficient G 0 dirs (Fin.elim0 : Fin 0 → Σ k, Fin (src k).val)
      (fun k => U k (src k)) (fun _ => 1) 1
  exact congrArg input (funext fun k => (nativePositionTupleSector_zero k).symm)

/-- Ordinary grouped labels in the native mesh comparison convention. -/
@[expose] def finiteWindowOrdinaryNativeLabels :
    NativePositionWordLabels (fun _ => SelectedScalarInputWord) :=
  ⟨fun _ q => q.1.val, fun _ q => Prod.fst ∘ q.2, fun _ q => selectedPlaneDirections ∘ q.2,
    fun _ q => q.1.property.1, fun _ q => q.1.property.2⟩

/-- Ordinary data from the grouped table in the label type of the native
mesh bound. Only the zeroth source slice enters the quartic comparison. -/
@[expose] noncomputable def finiteWindowOrdinaryNativeRows (U : SelectedPlaneWords) :
    NativePositionWords finiteWindowOrdinaryNativeLabels :=
  fun m q => U q.1.val m.val q.2 (fun _ => 0)

private theorem groupedOrdinaryCut_eq_smul_undivided
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (U : SelectedPlaneWords) {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord)
    (S : FiniteWindowPositiveCut p) :
    finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryT D g j L) U ⟨p,S⟩ =
      ((r+1 : ℕ) : ℂ)⁻¹ • nativePositionUndividedTupleRow finiteWindowOrdinaryNativeLabels
        D g j L (finiteWindowOrdinaryNativeRows U) p S := by
  let K := finiteWindowGroupedCut p S
  let G := nativePositionShellGeometryT D g j L
  let dirs := fun k => selectedPlaneDirections ∘ (p k).2
  let keep : Fin 0 → Σ _ : Fin (r+1), Fin 0 := Fin.elim0
  let V (k : Fin (r+1)) := U (p k).1.val 0 (p k).2 Fin.elim0
  let A := K.coefficient G 0 dirs keep V (fun _ => 1) 1
  have hColor : (fun _ : Fin 0 => (0 : Fin 3)) = Fin.elim0 := Subsingleton.elim _ _
  have hInput :
      A = nativePositionUndividedTupleRow finiteWindowOrdinaryNativeLabels
        D g j L (finiteWindowOrdinaryNativeRows U) p S := by
    have h := ordinaryCut_unit_eq_sectorZero K G dirs (fun k m => U (p k).1.val m.val (p k).2 (fun _ => 0))
    have hV (k : Fin (r+1)) : V k = U (p k).1.val 0 (p k).2 (fun _ => 0) :=
      congrArg (U (p k).1.val 0 (p k).2) hColor.symm
    exact (congrArg (fun Y => K.coefficient G 0 dirs keep Y (fun _ => 1) 1) (funext hV)).trans h
  calc
    _ = (((r+1 : ℂ)⁻¹) * ∏ k, (1 : ℂ)^((p k).1.val/2)) • A :=
      K.coefficient_eq_smul_unit G 0 dirs keep V (fun _ => 1) ((r+1 : ℂ)⁻¹)
    _ = ((r+1 : ℕ) : ℂ)⁻¹ • A := by
      congr 1
      simp
    _ = _ := congrArg (fun Y : VM K.degree 0 => ((r+1 : ℕ) : ℂ)⁻¹ • Y) hInput

private theorem groupedQuarticContact_eq_undivided
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : SelectedPlaneWords) (ζ : ℂ) {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord)
    (S : FiniteWindowPositiveCut p) :
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let G := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
    let K := finiteWindowGroupedCut p S
    let trim := K.trim (fun k => selectedPlaneDirections ∘ (p k).2) (nativePositionSourceDegree_le 0)
    let ν := nativePositionUndividedTupleRow finiteWindowOrdinaryNativeLabels D g j L
      (finiteWindowOrdinaryNativeRows U) p S
    let lab : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
    nativePositionContactAmplitude trim G K.colors ζ
      (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryT D g j L) U ⟨p,S⟩) lab =
    ζ⁻¹ ^ 2 * (((r+1 : ℕ) : ℂ)⁻¹ * nativePositionContactAmplitude trim G K.colors 1 ν lab) := by
  intro T R G K trim ν lab
  rw [groupedOrdinaryCut_eq_smul_undivided D g j L U p S]
  have hRescale := nativePositionContactAmplitude_eq_rescale (m := 0) trim G K.colors ζ
    (((r+1 : ℕ) : ℂ)⁻¹ • ν) lab
  rw [hRescale, show nativePositionLocalWordLabels.degree 0 lab = 4 from rfl,
    show (4 : ℕ) / 2 = 2 by decide]
  exact congrArg (fun x : ℂ => ζ⁻¹ ^ 2 * x)
    (nativePositionQuarticContactT_smul trim T R _ K.colors 1 ((r+1 : ℕ) : ℂ)⁻¹ ν)

/-- The canonical quartic sum of the grouped cuts at the native ratio
is the native undivided mesh comparison series with the outgoing
quartic field normalization. The singleton cut enters this equality
with the same logarithmic order factor as every other cut. -/
theorem finiteWindowGroupedNativeQuartic_eq_undivided
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    [Fact (0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius D / 2 * L))]
    (U : SelectedPlaneWords) (ζ : ℂ) :
    let T := packet7InitialRadius D / 2 * L
    let R := ((2 : ℝ)^j)⁻¹
    let G := nativePositionTrimGeometryT T R (inv_pos.mpr (pow_pos zero_lt_two _))
    (∑' p : Σ r, FiniteWindowGroupedCutIndex r,
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      nativePositionContactAmplitude (K.trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
        (nativePositionSourceDegree_le 0)) G K.colors ζ
        (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryT D g j L) U p.2)
        (.inr nativePositionLocalQuarticColors)) =
      ζ⁻¹ ^ 2 * nativePositionUndividedQuarticContacts finiteWindowOrdinaryNativeLabels D g j L
        (finiteWindowOrdinaryNativeRows U) := by
  intro T R G
  unfold nativePositionUndividedQuarticContacts
  rw [← tsum_mul_left]
  apply tsum_congr
  rintro ⟨r,p,S⟩
  exact groupedQuarticContact_eq_undivided D g j L U ζ p S

/-- Once the retained-cut contact sum has a signed period limit, the
undivided native mesh error identifies that value with the prescribed
canonical running quartic. -/
theorem finiteWindowGroupedNativeQuartic_eq_prescribed_of_mesh_and_limit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hζ : nativeDivisor D g (j+1) ≠ 0)
    (U : {L : ℝ // 0 < L} → SelectedPlaneWords) (b₀ : ℂ) :
    let Side := {L : ℝ // 0 < L}
    let l : Filter Side := comap Subtype.val atTop
    let c := packet7InitialRadius D
    let R := ((2 : ℝ)^j)⁻¹
    let T (L : Side) := c/2 * L.val
    let hT (L : Side) : Fact (0 < T L) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let Q := packet7C3Parameters D
    let Δ : ℂ := Q.sqrtDisc
    let ζ := nativeDivisor D g (j+1)
    let q (L : ℝ) := (finiteLocalValues c L
      (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g (j+1) L)).quartic
    let a (L : Side) :=
      letI : Fact (0 < T L) := hT L
      letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L).out⟩
      nativePositionUndividedQuarticContacts finiteWindowOrdinaryNativeLabels D g j L.val
        (finiteWindowOrdinaryNativeRows (U L))
    let b (L : Side) :=
      letI : Fact (0 < T L) := hT L
      letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L).out⟩
      ∑' p : Σ r, FiniteWindowGroupedCutIndex r,
        let K := finiteWindowGroupedCut p.2.1 p.2.2
        nativePositionContactAmplitude (K.trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
          (nativePositionSourceDegree_le 0)) (nativePositionTrimGeometryT (T L) R hR) K.colors ζ
          (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryT D g j L.val) (U L) p.2)
          (.inr nativePositionLocalQuarticColors)
    Tendsto (fun L => q L.val - Δ^2 * a L) l (𝓝 0) →
    Tendsto b l (𝓝 b₀) →
    b₀ = nativePositionPrescribedOrdinaryContacts D g (j+1) (.inr nativePositionLocalQuarticColors) := by
  intro Side l c R T hT hR Q Δ ζ q a b hMesh hContact
  have hEq (L : Side) : b L = ζ⁻¹ ^ 2 * a L := by
    letI : Fact (0 < T L) := hT L
    letI : Fact (0 < R*T L) := ⟨mul_pos hR (hT L).out⟩
    exact finiteWindowGroupedNativeQuartic_eq_undivided D g j L.val (U L) ζ
  have hNorm : Tendsto (fun L => ζ⁻¹ ^ 2 * q L.val - Δ^2 * b L) l (𝓝 0) := by
    have h := hMesh.const_mul (ζ⁻¹ ^ 2)
    rw [mul_zero] at h
    refine h.congr fun L => ?_
    rw [hEq]
    ring
  exact (nativePositionPlaneQuartic_eq_prescribed_of_normalized_error D g j hζ b b₀
    hNorm hContact).2

/-- Every noncanonical quartic label has zero contact on each cut.
The canonical sign has already collected all orders of the four colours. -/
theorem finiteWindowQuarticContact_eq_zero_of_noncanonical
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 0 dirs)
    (G : NativePositionTrimGeometry) (raw : Fin f → Bool × Bool) (ζ : ℂ)
    (U : VM f 0) (β : Fin 4 → Bool × Bool) (hβ : β ≠ nativePositionLocalQuarticColors) :
    nativePositionContactAmplitude (m := 0) trim G raw ζ U (.inr β) = 0 := by
  have hDegree : nativePositionLocalWordLabels.degree 0 (.inr β) = 4 := rfl
  by_cases hf : f = 4
  · subst f
    have h := nativePositionContactAmplitude_eq_rescale (m := 0) trim G raw ζ U (.inr β)
    rw [h]
    suffices hUnit : nativePositionContactAmplitude (m := 0) trim G raw 1 U (.inr β) = 0 by
      rw [hUnit, mul_zero]
    unfold nativePositionContactAmplitude
    rw [dite_eq_left hDegree.symm]
    simp only [show ¬ (4 : ℕ) = 2 by decide, dite_false, dite_true, Fin.cast_refl, Function.comp_id]
    change 1⁻¹ ^ (4/2 : ℕ) * ((trim.contactAmplitudes G U).map
      (fun p => nativePositionQuarticContactSign raw β * p.2)).sum = 0
    simp [nativePositionQuarticContactSign, hβ]
  · have hNe : f ≠ nativePositionLocalWordLabels.degree 0 (.inr β) := fun h => hf (h.trans hDegree)
    simp only [nativePositionContactAmplitude, dite_eq_right hNe]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
