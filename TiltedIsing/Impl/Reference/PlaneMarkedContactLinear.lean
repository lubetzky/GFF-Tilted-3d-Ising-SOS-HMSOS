-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactMassBound
import TiltedIsing.Impl.Reference.PlanePrescribedVertexTelescope
import TiltedIsing.Impl.Reference.PlaneRowsNeutral
import Mathlib.Tactic

/-! # A terminal row acts linearly on its one marked incoming word -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem nativePositionMarkedContactAmplitudeP_sub
    {f : ℕ} {dirs : Fin f → List (Fin 2)} (trim : NativePositionTrim f 1 dirs)
    (β : Fin f → Bool × Bool) (U V : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (l : NativePositionLocalLabel 1) :
    let read W := nativePositionContactAmplitude (m := 1) trim nativePositionTrimGeometryP β 1 W l
    read U - read V = read (U - V) := by
  intro read
  dsimp only [read, nativePositionContactAmplitude]
  split
  · cases trim with
    | keep => simp [NativePositionTrim.contactAmplitudes]
    | quadratic _ hm _ => omega
    | slope _ hm _ => omega
    | quartic _ hm _ => omega
    | marked h₂ hm ho =>
      simp only [NativePositionTrim.contactAmplitudes, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, nativePositionTrimFirstContact, nativePositionTrimGeometryP,
        AddMonoidHom.id_apply, sub_apply, mul_sub]
  · simp

private theorem retainedSubset_coefficient_sub_at_root
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    (hg : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/4)
    {r : ℕ} {f src : Fin (r+1) → ℕ} {β : ∀ l, Fin (f l) → Bool × Bool}
    (K : NativePositionRetainedSubset f β)
    (dirs : ∀ l, Fin (f l) → List (Fin 2)) (hDirs : ∀ l k, (dirs l k).length ≤ 2)
    (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin (src l))) (keep : Fin 1 → Σ l, Fin (src l))
    (U V Z : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
    (hOrd : ∀ l ≠ 0, U l = V l) (hZ : Z 0 = U 0 - V 0) (hZ' : ∀ l ≠ 0, Z l = U l)
    (scale : Fin (r+1) → ℂ) (κ : ℝ) (hκ : 0 ≤ κ)
    (hU : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(U l).variation) < ⊤)
    (hV : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(V l).variation) < ⊤) :
    let D := packet7C3SelectedChart P i
    let row Y := K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep Y scale 1
    row U - row V = row Z := by
  classical
  intro D row
  have hFinite (Q : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ)
      (hQ : ∀ l, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(Q l).variation) < ⊤)
      (l : Fin (r+1)) : IsFiniteMeasure (Q l).variation := by
    letI := hSlots l
    constructor
    rw [← lintegral_one]
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_one_le κ hκ _).trans_lt (hQ l)
  letI (l : Fin (r+1)) : IsFiniteMeasure (U l).variation := hFinite U hU l
  letI (l : Fin (r+1)) : IsFiniteMeasure (V l).variation := hFinite V hV l
  let S (a l : Fin (r+1)) := if l = a then U l - V l else if l < a then U l else V l
  have hTel := selectedPositionPlaneRetainedSubset_coefficientAtRatio_sub_eq_sum
    P i g j (nativeStepRatio D g j) hg hg K 0 dirs hDirs hSlots keep U V scale 1 κ hκ hU hV
  change row U - row V = ∑ a, row (S a) at hTel
  rw [hTel, Finset.sum_eq_single (0 : Fin (r+1))]
  · congr 1
    funext l
    by_cases hl : l = 0
    · subst l
      simpa only [S, ite_eq_left rfl] using hZ.symm
    · simp only [S, ite_eq_right hl, Fin.not_lt_zero]
      exact (hOrd l hl).symm.trans (hZ' l hl).symm
  · intro l _ hl
    exact K.coefficient_eq_zero_of_exists_zero D g j 0 dirs keep (S l) scale 1 l (by
      simp [S, hOrd l hl])
  · simp

/-- At a common ordinary input and ratio, subtracting two signed terminal
rows is exactly the same as reading their incoming marked difference.
The identity holds before summing the carry, unary and connected rows. -/
theorem selectedPositionPlaneMarkedContactRow_sub_of_commonOrdinary
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ)
    {I : Fin 2 → Type} (A : NativePositionWordLabels I) (U V : NativePositionWords A)
    (κ : ℝ) (hκ : 0 ≤ κ) (l : NativePositionLocalLabel 1)
    (hDirs : ∀ m h k, (A.directions m h k).length ≤ 2)
    (hU : ∀ m h, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(U m h).variation) < ⊤)
    (hV : ∀ m h, (∫⁻ x, referencePlanar_steinerWeight κ (((2 : ℝ)^j)⁻¹ • x) ∂(V m h).variation) < ⊤)
    (hOrd : U 0 = V 0)
    (hg : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/4) :
    let D := packet7C3SelectedChart P i
    let Z : NativePositionWords A := fun m h => if m = 0 then U m h else U m h - V m h
    let row Y := nativePositionPlaneMarkedContactRow A
      (nativePositionShellGeometryP D g j) (nativeDivisor D g j) Y l
    row U - row V = row Z := by
  classical
  intro D Z row
  let d := (nativeDivisor D g j)⁻¹
  funext τ
  change row U τ - row V τ = row Z τ
  rcases τ with ((p | ⟨p,K⟩) | ⟨n,p,K⟩)
  · dsimp only [row, nativePositionPlaneMarkedContactRow]
    have h := nativePositionMarkedContactAmplitudeP_sub (nativePositionCarryTrim A p) (A.colors 1 p)
      (d^(A.degree 1 p/2) • U 1 p) (d^(A.degree 1 p/2) • V 1 p) l
    dsimp only at h
    rw [← smul_sub] at h
    simpa only [Z, show (1 : Fin 2) ≠ 0 by decide, ite_false] using h
  · have hCoefficient := retainedSubset_coefficient_sub_at_root P i g j hg K.val
      (fun _ => A.directions 1 p) (fun _ => hDirs 1 p)
      (fun _ => ⟨.inl ⟨0,A.positive 1 p⟩⟩) (fun a => ⟨0,a⟩)
      (fun _ => U 1 p) (fun _ => V 1 p) (fun _ => Z 1 p)
      (fun q hq => (hq (Fin.eq_zero q)).elim) (by simp [Z])
      (fun q hq => (hq (Fin.eq_zero q)).elim)
      (fun _ => d) κ hκ (fun _ => hU 1 p) (fun _ => hV 1 p)
    dsimp only [row, nativePositionPlaneMarkedContactRow]
    rw [nativePositionMarkedContactAmplitudeP_sub]
    exact congrArg (fun W => nativePositionContactAmplitude (m := 1)
      (K.val.trim (fun _ => A.directions 1 p) (nativePositionSourceDegree_le 1))
      nativePositionTrimGeometryP K.val.colors 1 W l) hCoefficient
  · let dirs := fun q => A.directions _ (p q)
    let src (q : Fin (n+1+1)) := (nativePositionTupleSector 1 q).val
    let scale (q : Fin (n+1+1)) := if nativePositionTupleSector 1 q = 0 then 1 else d
    have hSame (q : Fin (n+1+1)) (hq : q ≠ 0) : U _ (p q) = V _ (p q) := by
      cases q using Fin.cases with
      | zero => exact (hq rfl).elim
      | succ q => exact congrFun hOrd _
    have hZ' (q : Fin (n+1+1)) (hq : q ≠ 0) : Z _ (p q) = U _ (p q) := by
      cases q using Fin.cases with
      | zero => exact (hq rfl).elim
      | succ q => rfl
    have hCoefficient := retainedSubset_coefficient_sub_at_root P i g j hg
      (src := src) K.val dirs (fun q => hDirs _ (p q))
      (fun q => ⟨.inl ⟨0,A.positive _ (p q)⟩⟩) (nativePositionTupleSource (m := 1) (r := n+1))
      (fun q => U _ (p q)) (fun q => V _ (p q)) (fun q => Z _ (p q))
      hSame rfl hZ' scale κ hκ
      (fun q => hU _ (p q)) (fun q => hV _ (p q))
    dsimp only [row, nativePositionPlaneMarkedContactRow]
    rw [nativePositionMarkedContactAmplitudeP_sub, hCoefficient]

/-- At a fixed ordinary input and terminal ratio the absolute sum of
the signed row difference costs only the marked difference mass. -/
theorem selectedPositionPlaneMarkedContactRow_difference_enorm_tsum_le_of_commonOrdinary
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 → ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ {I : Fin 2 → Type} (L : NativePositionWordLabels I)
        (U V : NativePositionWords L) (a A : ℝ), 0 < a → 0 < A →
      a + A/4 ≤ A → Γ ≤ (A/4)^2 → a + 4*Real.sqrt Γ ≤ A →
      (∀ m h k, (L.directions m h k).length ≤ 2) →
      (∀ m h, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(U m h).variation) < ⊤) →
      (∀ m h, (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(V m h).variation) < ⊤) →
      U 0 = V 0 →
      let d := (nativeDivisor D g j)⁻¹
      let E := nativeJetPlaneFamilyMass (L.degree 0) κ A R R (L.directions 0) (U 0)
      let Δ := nativeJetPlaneFamilyMass (L.degree 1) κ A R R (L.directions 1)
        (fun h => d^(L.degree 1 h/2) • (U 1 h - V 1 h))
      ENNReal.ofReal θ * E ≤ 1/2 →
      ∀ l : NativePositionLocalLabel 1,
        let row Y := nativePositionPlaneMarkedContactRow L
          (nativePositionShellGeometryP D g j) (nativeDivisor D g j) Y l
        (∑' τ, ‖row U τ - row V τ‖ₑ) ≤ 3 * ENNReal.ofReal ((a^2)⁻¹) * Δ := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hMass⟩ := selectedPositionPlaneMarkedContactRow_enorm_tsum_le_of_activity P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R hz κ hκ hcap I L U V a A ha hA hReserve hGram hConn hDirs hU hV hOrd
    d E Δ hSmall l row
  let Z : NativePositionWords L := fun m h => if m = 0 then U m h else U m h - V m h
  have hZ (m : Fin 2) (h : I m) :
      (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂(Z m h).variation) < ⊤ := by
    by_cases hm : m = 0
    · simpa only [Z, ite_eq_left hm] using hU m h
    · simp only [Z, ite_eq_right hm]
      refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_lt ?_
      rw [lintegral_add_measure]
      exact ENNReal.add_lt_top.mpr ⟨hU m h, hV m h⟩
  have h := hMass i g j (hz.trans (by norm_num)) κ hκ hcap L Z a A ha hA hReserve hGram hConn
    hDirs hZ (by simpa only [Z, ite_true] using hSmall) l
  have hDiff := selectedPositionPlaneMarkedContactRow_sub_of_commonOrdinary P i g j L U V
    κ hκ l hDirs hU hV hOrd hz
  change row U - row V = row Z at hDiff
  change (∑' τ, ‖(row U - row V) τ‖ₑ) ≤ _
  rw [hDiff]
  simpa only [row, Z, show (1 : Fin 2) ≠ 0 by decide, ite_false] using h

end TiltedIsing.Impl.Reference.Packet7R1
